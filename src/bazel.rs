//! Bazel 8 & 9 command execution and streaming `streamed_proto` ingestion.

use std::io::{self, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use tracing::{debug, info, warn};

use crate::graph::BuildGraph;
use crate::proto::{StreamedCqueryReader, StreamedProtoReader};

/// Whether to run unconfigured `bazel query` or platform/flag-aware `bazel cquery`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum QueryMode {
    #[default]
    Query,
    Cquery,
}

/// Options for invoking `bazel query` or `bazel cquery`.
#[derive(Debug, Clone)]
pub struct BazelQueryOptions {
    pub bazel_bin: String,
    pub workspace_path: PathBuf,
    pub query_expression: String,
    pub mode: QueryMode,
    pub platforms: Option<String>,
    pub universe_scope: Option<String>,
    pub startup_flags: Vec<String>,
    pub command_flags: Vec<String>,
    pub keep_going: bool,
    pub noimplicit_deps: bool,
    /// When true in `QueryMode::Query`, strip default attribute values, locations, and
    /// instantiation/definition stacks from Bazel's `streamed_proto` output and skip
    /// computing rule `intrinsic_hash` digests (used by `index-skr1` metadata enrichment).
    pub metadata_only: bool,
}

impl Default for BazelQueryOptions {
    fn default() -> Self {
        Self {
            bazel_bin: "bazel".to_string(),
            workspace_path: PathBuf::from("."),
            query_expression: "//...:*".to_string(),
            mode: QueryMode::Query,
            platforms: None,
            universe_scope: None,
            startup_flags: Vec::new(),
            command_flags: Vec::new(),
            keep_going: false,
            noimplicit_deps: false,
            metadata_only: false,
        }
    }
}

/// Runs `bazel query --output=streamed_proto --order_output=no` and streams
/// the resulting protobuf targets directly into a compact `BuildGraph`.
/// Retries up to 2 times on transient Bazel server/JVM startup errors (e.g.
/// `embedded_tools` extraction race, server crash, or exit codes 36/37).
pub fn query_build_graph(opts: &BazelQueryOptions) -> Result<BuildGraph> {
    const MAX_ATTEMPTS: u32 = 3;
    let mut attempt = 1u32;
    loop {
        match query_build_graph_once(opts) {
            Ok(graph) => return Ok(graph),
            Err(err) => {
                if attempt < MAX_ATTEMPTS && is_transient_bazel_error(&err.to_string()) {
                    let delay = Duration::from_secs(u64::from(attempt));
                    warn!(
                        attempt,
                        max_attempts = MAX_ATTEMPTS,
                        delay_secs = delay.as_secs(),
                        error = %err,
                        "transient bazel query error; retrying"
                    );
                    std::thread::sleep(delay);
                    attempt += 1;
                    continue;
                }
                return Err(err);
            }
        }
    }
}

fn is_transient_bazel_error(msg: &str) -> bool {
    // Exit codes 36 (local environmental error) and 37 (unhandled Bazel exception).
    if msg.contains("status exit status: 36")
        || msg.contains("status exit status: 37")
        || msg.contains("exit code: 36")
        || msg.contains("exit code: 37")
    {
        return true;
    }
    const PATTERNS: &[&str] = &[
        "embedded_tools",
        "tzdb.dat",
        "Server terminated abruptly",
        "FATAL: bazel crashed",
        "Error communicating with Bazel server",
        "Another command",
        "corrupt installation",
        "Connection refused",
    ];
    PATTERNS.iter().any(|p| msg.contains(p))
}

fn query_build_graph_once(opts: &BazelQueryOptions) -> Result<BuildGraph> {
    let mut cmd = Command::new(&opts.bazel_bin);
    cmd.current_dir(&opts.workspace_path);

    for flag in &opts.startup_flags {
        cmd.arg(flag);
    }

    match opts.mode {
        QueryMode::Query => {
            cmd.arg("query")
                .arg("--noshow_progress")
                .arg("--output=streamed_proto")
                .arg("--order_output=no")
                .arg("--noproto:flatten_selects");
            if opts.metadata_only {
                cmd.arg("--noproto:default_values")
                    .arg("--noproto:locations")
                    .arg("--noproto:instantiation_stack")
                    .arg("--noproto:definition_stack");
            }
        }
        QueryMode::Cquery => {
            cmd.arg("cquery")
                .arg("--noshow_progress")
                .arg("--output=streamed_proto");
            if opts.metadata_only {
                cmd.arg("--noproto:default_values")
                    .arg("--noproto:locations")
                    .arg("--noproto:instantiation_stack")
                    .arg("--noproto:definition_stack")
                    .arg("--noproto:include_starlark_rule_env")
                    .arg("--proto:output_rule_attrs=tags,actual,tests,includes");
            }
            if let Some(plat) = &opts.platforms {
                cmd.arg(format!("--platforms={plat}"));
            }
            if let Some(scope) = &opts.universe_scope {
                cmd.arg(format!("--universe_scope={scope}"));
            }
        }
    }

    if opts.keep_going {
        cmd.arg("--keep_going");
    }
    if opts.noimplicit_deps {
        cmd.arg("--noimplicit_deps");
    }
    for flag in &opts.command_flags {
        cmd.arg(flag);
    }

    cmd.arg(&opts.query_expression);
    let what = match opts.mode {
        QueryMode::Query => "bazel query",
        QueryMode::Cquery => "bazel cquery",
    };
    // Bazel returns exit code 3 for partial success when --keep_going is set.
    let (mut graph, partial_keep_going) =
        run_streaming(&mut cmd, what, opts.keep_going, |out| {
            let root = Some(opts.workspace_path.as_path());
            Ok(match opts.mode {
                QueryMode::Query => {
                    if opts.metadata_only {
                        BuildGraph::from_streamed_proto_metadata_only(
                            &mut StreamedProtoReader::new(out),
                            root,
                        )?
                    } else {
                        BuildGraph::from_streamed_proto(&mut StreamedProtoReader::new(out), root)?
                    }
                }
                QueryMode::Cquery => {
                    if opts.metadata_only {
                        BuildGraph::from_streamed_cquery_metadata_only(
                            &mut StreamedCqueryReader::new(out),
                            root,
                        )?
                    } else {
                        BuildGraph::from_streamed_cquery(&mut StreamedCqueryReader::new(out), root)?
                    }
                }
            })
        })?;
    graph.partial_keep_going = partial_keep_going;

    info!(targets = graph.nodes.len(), partial_keep_going, "ingested build graph from bazel");
    Ok(graph)
}

const MAX_STDERR_BYTES: u64 = 256 * 1024;
/// How long a child may take to report its own exit status after its output failed to decode.
const EXIT_GRACE: Duration = Duration::from_secs(2);

/// Runs one Bazel command and decodes its stdout while the command runs. Every failure carries the
/// exit status and stderr, because a truncated stream is usually only a symptom of a Bazel error.
/// Returns `true` in the second field for exit code 3 when `allow_partial` is set.
pub(crate) fn run_streaming<T>(
    cmd: &mut Command,
    what: &str,
    allow_partial: bool,
    decode: impl FnOnce(BufReader<ChildStdout>) -> Result<T>,
) -> Result<(T, bool)> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    debug!(?cmd, "spawning bazel");
    let mut child = cmd
        .spawn()
        .with_context(|| format!("failed to spawn `{}` for {what}", cmd.get_program().display()))?;
    let stdout = child.stdout.take().context("failed to capture bazel stdout")?;
    let mut stderr = child.stderr.take().context("failed to capture bazel stderr")?;
    // Drain stderr on its own thread so verbose output cannot fill the pipe and block stdout.
    let drain = std::thread::spawn(move || {
        let mut kept = Vec::new();
        let _ = stderr.by_ref().take(MAX_STDERR_BYTES).read_to_end(&mut kept);
        let _ = io::copy(&mut stderr, &mut io::sink());
        kept
    });

    let decoded = decode(BufReader::with_capacity(1024 * 1024, stdout));
    let status = if decoded.is_ok() {
        child.wait()?
    } else {
        wait_or_kill(&mut child)?
    };
    let stderr = drain.join().unwrap_or_default();
    let stderr = String::from_utf8_lossy(&stderr);
    let stderr = stderr.trim();

    let value = decoded.with_context(|| {
        format!("failed to decode streamed_proto from {what} with status {status}:\n{stderr}")
    })?;
    let partial = allow_partial && status.code() == Some(3);
    if !status.success() && !partial {
        bail!("{what} failed with status {status}:\n{stderr}");
    }
    Ok((value, partial))
}

fn wait_or_kill(child: &mut Child) -> io::Result<ExitStatus> {
    let deadline = Instant::now() + EXIT_GRACE;
    while Instant::now() < deadline {
        if let Some(status) = child.try_wait()? {
            return Ok(status);
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    child.kill()?;
    child.wait()
}

/// Discovers default Bazel 8/9 global seed files present in the workspace,
/// recursively following `import`/`try-import` directives inside `.bazelrc` and
/// `//pkg:file` references inside `MODULE.bazel`.
/// Delegates to the unified workspace policy layer (`crate::policy::discover_global_seeds`).
pub fn discover_default_seeds(workspace_path: &Path) -> Vec<PathBuf> {
    crate::policy::discover_global_seeds(workspace_path).paths
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_sh(script: &str, allow_partial: bool, decodes: bool) -> Result<((), bool)> {
        run_streaming(Command::new("sh").args(["-c", script]), "sh", allow_partial, |_| {
            if decodes { Ok(()) } else { bail!("bad frame") }
        })
    }

    #[test]
    fn only_an_allowed_exit_code_3_is_partial() {
        assert!(!run_sh("exit 0", true, true).unwrap().1);
        assert!(run_sh("exit 3", true, true).unwrap().1);
        assert!(run_sh("exit 3", false, true).is_err());
        assert!(run_sh("exit 1", true, true).is_err());
    }

    #[test]
    fn a_failed_child_reports_its_own_status_and_all_of_its_stderr() {
        let script = "head -c 100000 /dev/zero | tr '\\0' x >&2; echo END >&2; sleep 0.2; exit 37";
        let msg = format!("{:#}", run_sh(script, false, false).unwrap_err());
        assert!(msg.contains("exit status: 37") && msg.contains("xEND"), "{}", &msg[msg.len() - 200..]);
    }

    #[test]
    fn classifies_transient_vs_permanent_bazel_errors() {
        assert!(is_transient_bazel_error(
            "bazel query failed with status exit status: 1:\nCaused by: java.io.FileNotFoundException: /cache/embedded_tools/jdk/lib/tzdb.dat"
        ));
        assert!(is_transient_bazel_error(
            "bazel query failed with status exit status: 37:\nServer terminated abruptly"
        ));
        assert!(!is_transient_bazel_error(
            "bazel query failed with status exit status: 7:\nERROR: no such package 'foo': BUILD file not found"
        ));
    }
}
