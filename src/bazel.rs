//! Bazel 8 & 9 command execution and streaming `streamed_proto` ingestion.

use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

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
        }
        QueryMode::Cquery => {
            cmd.arg("cquery")
                .arg("--noshow_progress")
                .arg("--output=streamed_proto");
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
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());

    debug!(?cmd, "spawning bazel");
    let mut child = cmd
        .spawn()
        .with_context(|| format!("failed to spawn `{}`", opts.bazel_bin))?;

    let stdout = child
        .stdout
        .take()
        .context("failed to capture bazel stdout")?;
    // Drain stderr concurrently on a bounded background thread so verbose Bazel output
    // can never deadlock the pipe while we stream stdout.
    let stderr_handle = child.stderr.take().map(|mut err| {
        std::thread::spawn(move || {
            use std::io::Read as _;
            const MAX_STDERR: usize = 256 * 1024;
            let mut buf = Vec::new();
            let mut chunk = [0u8; 8192];
            while let Ok(n) = err.read(&mut chunk) {
                if n == 0 {
                    break;
                }
                let rem = MAX_STDERR.saturating_sub(buf.len());
                if rem > 0 {
                    buf.extend_from_slice(&chunk[..n.min(rem)]);
                }
            }
            buf
        })
    });

    let buf_reader = BufReader::with_capacity(1024 * 1024, stdout);
    let decode_res = match opts.mode {
        QueryMode::Query => {
            let mut proto_reader = StreamedProtoReader::new(buf_reader);
            BuildGraph::from_streamed_proto(&mut proto_reader, Some(&opts.workspace_path))
                .context("failed to decode streamed_proto from bazel query")
        }
        QueryMode::Cquery => {
            let mut cquery_reader = StreamedCqueryReader::new(buf_reader);
            BuildGraph::from_streamed_cquery(&mut cquery_reader, Some(&opts.workspace_path))
                .context("failed to decode streamed_proto from bazel cquery")
        }
    };
    let mut graph = match decode_res {
        Ok(g) => g,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            if let Some(h) = stderr_handle {
                let _ = h.join();
            }
            return Err(e);
        }
    };

    let status = child.wait()?;
    let stderr_bytes = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    // Bazel returns exit code 3 for partial success when --keep_going is set.
    let partial_keep_going = opts.keep_going && status.code() == Some(3);
    let ok_exit = status.success() || partial_keep_going;
    if !ok_exit {
        let stderr = String::from_utf8_lossy(&stderr_bytes);
        bail!(
            "bazel query failed with status {}:\n{}",
            status,
            stderr.trim()
        );
    }
    graph.partial_keep_going = partial_keep_going;

    info!(targets = graph.nodes.len(), partial_keep_going, "ingested build graph from bazel");
    Ok(graph)
}

/// Discovers default Bazel 8/9 global seed files present in the workspace,
/// recursively following `import %workspace%/...` and `try-import %workspace%/...`
/// directives inside `.bazelrc`.
/// Note: `MODULE.bazel.lock` is handled granularly per-repo by `BzlmodDigests`.
pub fn discover_default_seeds(workspace_path: &Path) -> Vec<PathBuf> {
    const CANDIDATES: &[&str] = &[
        "MODULE.bazel",
        "REPO.bazel",
        "WORKSPACE",
        "WORKSPACE.bazel",
        "WORKSPACE.bzlmod",
        ".bazelversion",
        ".bazelrc",
        ".bazelignore",
    ];
    let mut seeds = Vec::new();
    for rel in CANDIDATES {
        let rel_path = PathBuf::from(rel);
        if workspace_path.join(&rel_path).is_file() {
            seeds.push(rel_path);
        }
    }
    collect_imported_bazelrc(workspace_path, Path::new(".bazelrc"), &mut seeds);
    collect_module_bazel_includes(workspace_path, Path::new("MODULE.bazel"), &mut seeds);
    seeds.sort();
    seeds.dedup();
    seeds
}

fn collect_module_bazel_includes(workspace_path: &Path, rel_mod: &Path, out: &mut Vec<PathBuf>) {
    let mut visited = std::collections::HashSet::new();
    visited.insert(rel_mod.to_path_buf());
    collect_module_bazel_includes_inner(workspace_path, rel_mod, &mut visited, out);
}

fn collect_module_bazel_includes_inner(
    workspace_path: &Path,
    rel_mod: &Path,
    visited: &mut std::collections::HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) {
    let full = workspace_path.join(rel_mod);
    let Ok(raw) = std::fs::read_to_string(&full) else {
        return;
    };
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        // Skip Starlark `#` line comments so apostrophes (e.g. `# don't`) never swallow later strings.
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'"' || b == b'\'' {
            let quote = b;
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() {
                if bytes[j] == b'\\' && j + 1 < bytes.len() {
                    j += 2;
                    continue;
                }
                if bytes[j] == quote {
                    break;
                }
                if bytes[j] == b'\n' {
                    break;
                }
                j += 1;
            }
            if j < bytes.len() && bytes[j] == quote {
                let lit = &raw[start..j];
                if let Some(rest) = lit.strip_prefix("//")
                    && let Some((pkg, target)) = rest.split_once(':')
                    && !target.is_empty()
                    && !pkg.contains('*')
                    && !target.contains('*')
                {
                    let file_path = if pkg.is_empty() {
                        target.to_string()
                    } else {
                        format!("{pkg}/{target}")
                    };
                    let next_rel = PathBuf::from(file_path.replace('\\', "/"));
                    if !next_rel.components().any(|c| {
                        matches!(
                            c,
                            std::path::Component::ParentDir | std::path::Component::RootDir
                        )
                    }) {
                        if !out.contains(&next_rel) {
                            out.push(next_rel.clone());
                        }
                        if visited.insert(next_rel.clone())
                            && next_rel.to_string_lossy().ends_with(".MODULE.bazel")
                            && workspace_path.join(&next_rel).is_file()
                        {
                            collect_module_bazel_includes_inner(
                                workspace_path,
                                &next_rel,
                                visited,
                                out,
                            );
                        }
                    }
                }
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }
}

fn strip_bazelrc_comment(s: &str) -> &str {
    let mut in_quote: Option<u8> = None;
    let bytes = s.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        match in_quote {
            Some(q) if b == q => in_quote = None,
            Some(_) => {}
            None if b == b'"' || b == b'\'' => in_quote = Some(b),
            None if b == b'#' => return &s[..i],
            None => {}
        }
    }
    s
}

fn collect_imported_bazelrc(workspace_path: &Path, rel_rc: &Path, out: &mut Vec<PathBuf>) {
    let mut visited = std::collections::HashSet::new();
    visited.insert(rel_rc.to_path_buf());
    collect_imported_bazelrc_inner(workspace_path, rel_rc, &mut visited, out);
}

fn collect_imported_bazelrc_inner(
    workspace_path: &Path,
    rel_rc: &Path,
    visited: &mut std::collections::HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) {
    let full = workspace_path.join(rel_rc);
    let Ok(contents) = std::fs::read_to_string(&full) else {
        return;
    };
    for line in contents.lines() {
        let trimmed = strip_bazelrc_comment(line).trim();
        if trimmed.is_empty() {
            continue;
        }
        let Some((directive, rest)) = trimmed.split_once(char::is_whitespace) else {
            continue;
        };
        if directive != "import" && directive != "try-import" {
            continue;
        }
        let raw_target = rest.trim().trim_matches('"').trim_matches('\'');
        let target = raw_target
            .strip_prefix("%workspace%/")
            .unwrap_or(raw_target)
            .trim_start_matches("./");
        if target.is_empty() || target.starts_with('/') || target.starts_with('\\') {
            continue;
        }
        let next_rel = PathBuf::from(target.replace('\\', "/"));
        if next_rel
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir | std::path::Component::RootDir))
        {
            continue;
        }
        // Always include referenced `import`/`try-import` paths in default seeds even when absent
        // on disk at `base_sha` or `HEAD`, so adding/deleting a `try-import` `.bazelrc` always
        // triggers root-global invalidation (N23).
        if !out.contains(&next_rel) {
            out.push(next_rel.clone());
        }
        if visited.insert(next_rel.clone()) && workspace_path.join(&next_rel).is_file() {
            collect_imported_bazelrc_inner(workspace_path, &next_rel, visited, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
