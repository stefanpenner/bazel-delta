//! Bazel 8 & 9 command execution and streaming `streamed_proto` ingestion.

use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, bail};
use tracing::{debug, info};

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
pub fn query_build_graph(opts: &BazelQueryOptions) -> Result<BuildGraph> {
    let mut cmd = Command::new(&opts.bazel_bin);
    cmd.current_dir(&opts.workspace_path);

    for flag in &opts.startup_flags {
        cmd.arg(flag);
    }

    match opts.mode {
        QueryMode::Query => {
            cmd.arg("query")
                .arg("--output=streamed_proto")
                .arg("--order_output=no");
        }
        QueryMode::Cquery => {
            cmd.arg("cquery").arg("--output=streamed_proto");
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

    let buf_reader = BufReader::with_capacity(1024 * 1024, stdout);
    let graph = match opts.mode {
        QueryMode::Query => {
            let mut proto_reader = StreamedProtoReader::new(buf_reader);
            BuildGraph::from_streamed_proto(&mut proto_reader, Some(&opts.workspace_path))
                .context("failed to decode streamed_proto from bazel query")?
        }
        QueryMode::Cquery => {
            let mut cquery_reader = StreamedCqueryReader::new(buf_reader);
            BuildGraph::from_streamed_cquery(&mut cquery_reader, Some(&opts.workspace_path))
                .context("failed to decode streamed_proto from bazel cquery")?
        }
    };

    let output = child.wait_with_output()?;
    // Bazel returns exit code 3 for partial success when --keep_going is set.
    let ok_exit = output.status.success() || (opts.keep_going && output.status.code() == Some(3));
    if !ok_exit {
        let stderr = String::from_utf8_lossy(&output.stderr);
        bail!(
            "bazel query failed with status {}:\n{}",
            output.status,
            stderr.trim()
        );
    }

    info!(targets = graph.nodes.len(), "ingested build graph from bazel");
    Ok(graph)
}

/// Discovers default Bazel 8/9 global seed files present in the workspace,
/// recursively following `import %workspace%/...` and `try-import %workspace%/...`
/// directives inside `.bazelrc`.
/// Note: `MODULE.bazel.lock` is handled granularly per-repo by `BzlmodDigests`.
pub fn discover_default_seeds(workspace_path: &Path) -> Vec<PathBuf> {
    const CANDIDATES: &[&str] = &["MODULE.bazel", ".bazelversion", ".bazelrc"];
    let mut seeds = Vec::new();
    for rel in CANDIDATES {
        let rel_path = PathBuf::from(rel);
        if workspace_path.join(&rel_path).is_file() {
            seeds.push(rel_path);
        }
    }
    collect_imported_bazelrc(workspace_path, Path::new(".bazelrc"), &mut seeds);
    seeds.sort();
    seeds.dedup();
    seeds
}

fn collect_imported_bazelrc(workspace_path: &Path, rel_rc: &Path, out: &mut Vec<PathBuf>) {
    let full = workspace_path.join(rel_rc);
    let Ok(contents) = std::fs::read_to_string(&full) else {
        return;
    };
    for line in contents.lines() {
        let trimmed = line.trim();
        let imported = trimmed
            .strip_prefix("import ")
            .or_else(|| trimmed.strip_prefix("try-import "));
        if let Some(raw_target) = imported {
            let target = raw_target
                .trim()
                .trim_start_matches("%workspace%/")
                .trim_start_matches("./");
            if target.is_empty() || target.starts_with('/') {
                continue;
            }
            let next_rel = PathBuf::from(target);
            if !out.contains(&next_rel) && workspace_path.join(&next_rel).is_file() {
                out.push(next_rel.clone());
                collect_imported_bazelrc(workspace_path, &next_rel, out);
            }
        }
    }
}
