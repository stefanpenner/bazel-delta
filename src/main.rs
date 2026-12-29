mod cli_diff;
use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result};
use clap::{Parser, Subcommand, ValueEnum};
use tracing::info;

use bazel_delta::aquery::query_action_index;
use bazel_delta::baseline::{
    IndexWireFormat, ReverseIndex, publish_baseline_tgr1, resolve_all_skr1_paths,
    resolve_latest_baseline_for_branch, resolve_skr1_path, write_tgr1_atomic,
};
use bazel_delta::bazel::{BazelQueryOptions, QueryMode, query_build_graph};
use bazel_delta::bzlmod::BzlmodDigests;
use bazel_delta::git::{
    canonicalize_file_changes, git_name_status_with_gitlinks, read_file_at_ref,
};
use bazel_delta::graph::{NodeId, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::mq_impact::{
    ImpactRequest, ImpactResponse, MqImpactConfig, PrecheckedMqGit, build_file_package,
    evaluate_mq_batch_tgr1_with_git, run_mq_impact as query_mq_impact,
};
use bazel_delta::policy::{
    SnapshotAnalysisOptions, WorkspaceScope, capture_clean_attribution, discover_global_seeds,
    git_tree_sha, git_workspace_scope, index_flags_fingerprint_for_workspace,
    is_workspace_complete_query, observe_git_revision_state,
    resolve_expected_index_flags_with_scope, resolve_git_object, resolve_stored_git_object,
    snapshot_flags_fingerprint_full, verify_clean_attribution_stable,
};
use bazel_delta::skr1::{FEAT_WORKSPACE_COMPLETE, Skr1Index};
use bazel_delta::snapshot::{
    DiffFilter, Snapshot, SnapshotFormat, SnapshotProvenance, try_diff_snapshots,
};
use bazel_delta::tcb::{self, DriftInput, TargetFilter, target_matches_filter};
use bazel_delta::tgr1::{Tgr1Index, Tgr1ReuseDecision, Tgr1ReuseRequest};

#[derive(Parser)]
#[command(
    name = "bazel-delta",
    version,
    about = "Absurdly fast Bazel 8 & 9 target determinator and bazel-diff alternative"
)]
struct Cli {
    /// Enable verbose logging (`-v` for info, `-vv` for debug).
    #[arg(short, long, action = clap::ArgAction::Count, global = true)]
    verbose: u8,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum FormatArg {
    Binary,
    Json,
}

impl From<FormatArg> for SnapshotFormat {
    fn from(v: FormatArg) -> Self {
        match v {
            FormatArg::Binary => SnapshotFormat::Binary,
            FormatArg::Json => SnapshotFormat::Json,
        }
    }
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum IndexFormatArg {
    /// Collapsed target reverse graph (`TGR1` v1 — ~50x smaller, <2 ms lookup).
    Tgr1,
    /// Retired legacy format flag; writes `TGR1` v1 instead.
    Skr1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum IndexEngineArg {
    /// Direct `bazel cquery` -> `TGR1` target graph (declared-complete, no action contraction).
    Cquery,
    /// Legacy `bazel aquery` -> `SKR1` -> `TGR1` action-graph contraction.
    Aquery,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum CacheKeyKind {
    Snapshot,
    Stat,
    Tgr1,
}

#[derive(Subcommand, Debug)]
enum Commands {
    /// Generate BLAKE3 Merkle-DAG target hashes for the current workspace state.
    GenerateHashes(GenerateHashesArgs),

    /// Compute impacted targets by diffing two hash snapshots.
    GetImpactedTargets(GetImpactedTargetsArgs),

    /// Fast single-query reverse-dependency target determinator from changed files or a git ref.
    Rdeps(RdepsArgs),

    /// Git-aware PR target determinator: diffs HEAD (or working tree) against `--base <ref>`,
    /// narrows changed files + changed `MODULE.bazel.lock` external repos, and returns impacted targets.
    Diff(cli_diff::DiffArgs),

    /// Single-query `git-mq` batch impact plugin (`ImpactRequest` JSON v1 on stdin -> `ImpactResponse` JSON v1 on stdout).
    MqImpact(MqImpactArgs),

    /// Build a zero-Bazel `SKR1` inverted action/dependency index from Bazel `aquery` (+ optional `query` metadata).
    IndexSkr1(IndexSkr1Args),

    /// Print a deterministic, self-versioning CI cache key for snapshots or stat caches.
    CacheKey(CacheKeyArgs),

    /// Inspect metadata and statistics of a snapshot (`BDLT`) or reverse index (`TGR1`/`SKR1`).
    Inspect(InspectArgs),
}

#[derive(clap::Args, Debug)]
struct GenerateHashesArgs {
    /// Output snapshot file path.
    output: PathBuf,

    /// Path to the Bazel workspace root.
    #[arg(short = 'w', long = "workspacePath", default_value = ".")]
    workspace_path: PathBuf,

    /// Path to the bazel binary.
    #[arg(short = 'b', long = "bazelPath", default_value = "bazel")]
    bazel_path: String,

    /// Bazel query expression to hash.
    #[arg(short = 'q', long, default_value = "//...:*")]
    query: String,

    /// Use `bazel cquery` (configuration & platform-aware `select()` resolution).
    #[arg(long)]
    cquery: bool,

    /// Target platform label for `--cquery` (passed as `--platforms=<label>`).
    #[arg(long)]
    platforms: Option<String>,

    /// Optional `--universe_scope` for `--cquery`.
    #[arg(long = "universe-scope")]
    universe_scope: Option<String>,

    /// Optional path to persistent `(mtime, size, ino)` file hash cache.
    #[arg(long)]
    cache: Option<PathBuf>,

    /// Output snapshot format (`binary` is zstd-compressed BDLT; `json` is bazel-diff compatible).
    #[arg(long, value_enum, default_value_t = FormatArg::Binary)]
    format: FormatArg,

    /// Additional seed files whose changes invalidate all targets.
    #[arg(long = "seed-filepaths", value_delimiter = ',')]
    seed_filepaths: Vec<PathBuf>,

    /// Disable automatic inclusion of MODULE.bazel / MODULE.bazel.lock / .bazelrc as seed files.
    #[arg(long)]
    no_default_seeds: bool,

    /// Include non-rule targets (source files, generated files, etc.) in the snapshot.
    #[arg(long)]
    include_all_targets: bool,

    /// Pass `--keep_going` to `bazel query`.
    #[arg(long)]
    keep_going: bool,

    /// Pass `--noimplicit_deps` to `bazel query`.
    #[arg(long)]
    noimplicit_deps: bool,

    /// Optional HTTP(S) PUT URL to automatically upload the generated snapshot
    /// (also configurable via `BAZEL_DELTA_UPLOAD_URL`).
    #[arg(long = "upload-url", env = "BAZEL_DELTA_UPLOAD_URL")]
    upload_url: Option<String>,

    /// Skip automatic snapshot upload even if `BAZEL_DELTA_UPLOAD_URL` is set.
    #[arg(long)]
    no_upload: bool,

    /// Extra Bazel startup flags.
    #[arg(long = "bazelStartupOptions", value_delimiter = ' ')]
    startup_flags: Vec<String>,

    /// Extra Bazel query command flags.
    #[arg(long = "bazelCommandOptions", value_delimiter = ' ')]
    command_flags: Vec<String>,

    /// Opt into content-addressed Git tree SHA (`HEAD^{tree}`) provenance attribution so
    /// squash-merged commits sharing the same tree reuse this snapshot without re-hashing.
    #[arg(long = "tree-sha")]
    tree_sha: bool,

    /// Fail with a non-zero exit code if clean, complete, non-partial Git attribution cannot be
    /// verified before and after hashing (recommended for authoritative CI baseline publishing).
    #[arg(long = "require-clean-attribution")]
    require_clean_attribution: bool,
}

#[derive(clap::Args, Debug)]
struct GetImpactedTargetsArgs {
    /// Starting (baseline) hash snapshot file.
    #[arg(short = 's', long = "startingHashes")]
    starting_hashes: PathBuf,

    /// Final (target) hash snapshot file.
    #[arg(short = 'f', long = "finalHashes")]
    final_hashes: PathBuf,

    /// Optional output file (prints to stdout if omitted).
    #[arg(short = 'o', long = "output")]
    output: Option<PathBuf>,

    /// Filter by rule class (supports leading/trailing `*`, e.g. `*_test`).
    #[arg(long = "rule-class", value_delimiter = ',')]
    rule_classes: Vec<String>,

    /// Only include targets with at least one of these tags.
    #[arg(long = "include-tag", value_delimiter = ',')]
    include_tags: Vec<String>,

    /// Exclude targets with any of these tags (e.g. `manual`).
    #[arg(long = "exclude-tag", value_delimiter = ',')]
    exclude_tags: Vec<String>,

    /// Include targets tagged `manual` (excluded by default to match Bazel `//...` semantics).
    #[arg(long)]
    include_manual: bool,

    /// Output as JSON object (`{ "added": [...], "modified": [...], "removed": [...] }`).
    #[arg(long)]
    json: bool,
}

#[derive(clap::Args, Debug)]
struct RdepsArgs {
    /// Path to the Bazel workspace root.
    #[arg(short = 'w', long = "workspacePath", default_value = ".")]
    workspace_path: PathBuf,

    /// Path to the bazel binary.
    #[arg(short = 'b', long = "bazelPath", default_value = "bazel")]
    bazel_path: String,

    /// Bazel query expression for the target universe.
    #[arg(short = 'q', long, default_value = "//...:*")]
    query: String,

    /// Explicit workspace-relative changed file paths.
    #[arg(long = "changed-files", value_delimiter = ',')]
    changed_files: Vec<String>,

    /// Git base ref to diff against (e.g. `origin/main` or `HEAD~1`).
    #[arg(long = "git-base")]
    git_base: Option<String>,

    /// Optional git head ref (defaults to working tree if omitted).
    #[arg(long = "git-head")]
    git_head: Option<String>,

    /// Exclude targets with any of these tags.
    #[arg(long = "exclude-tag", value_delimiter = ',')]
    exclude_tags: Vec<String>,

    /// Repeatable `test_suite` label(s) whose transitive member targets bypass default `manual` exclusion.
    #[arg(long = "include-suite")]
    include_suites: Vec<String>,
}

#[derive(clap::Args, Debug)]
struct MqImpactArgs {
    /// Path to the Bazel workspace root.
    #[arg(short = 'w', long = "workspacePath", default_value = ".")]
    workspace_path: PathBuf,

    /// Path to the bazel binary.
    #[arg(short = 'b', long = "bazelPath", default_value = "bazel")]
    bazel_path: String,

    /// Bazel query expression used to ingest the build graph.
    #[arg(short = 'q', long, default_value = "//...:*")]
    query: String,

    /// Repeatable universe patterns (e.g. `//...`, `//rbe:verify_matrix`).
    #[arg(long = "universe")]
    universe: Vec<String>,

    /// Repeatable target labels always included in every scoped `verify` set.
    #[arg(long = "always-verify")]
    always_verify: Vec<String>,

    /// Repeatable target labels ignored for scoped `affected`/`verify` (same semantics as `mq-ignore-affected` tag).
    #[arg(long = "exclude-affected")]
    exclude_affected: Vec<String>,

    /// Repeatable workspace-relative path globs that force a `structural` barrier.
    #[arg(long = "barrier-path")]
    barrier_paths: Vec<String>,

    /// Optional SKR1 reverse-index file or `.git/mq/cache` directory for `< 1 ms` zero-Bazel batch impact.
    #[arg(long = "skr1")]
    skr1: Option<PathBuf>,

    /// Optional expected SKR1 flags fingerprint (defaults to `MQ_SKR1_FLAGS_HASH` if set).
    #[arg(long = "flags-hash")]
    flags_hash: Option<String>,
}

#[derive(clap::Args, Debug)]
struct IndexSkr1Args {
    /// Path to the Bazel workspace root.
    #[arg(short = 'w', long = "workspacePath", default_value = ".")]
    workspace_path: PathBuf,

    /// Path to the bazel binary.
    #[arg(short = 'b', long = "bazelPath", default_value = "bazel")]
    bazel_path: String,

    /// Bazel `aquery` target expression (default `//...`).
    #[arg(short = 'q', long, default_value = "//...")]
    query: String,

    /// Direct output `.skr1` or `.skr1.zst` file path.
    #[arg(short = 'o', long)]
    output: Option<PathBuf>,

    /// Unified `.git/mq/cache` directory to atomically publish into `baselines/<id>/rdeps.skr1`
    /// and update `baselines/latest/<branch>-<flags>`.
    #[arg(long = "cache-dir")]
    cache_dir: Option<PathBuf>,

    /// Branch name used for `baselines/latest/<branch>-<flags>` symlink.
    #[arg(long, default_value = "master")]
    branch: String,

    /// Flags/platform fingerprint embedded in the `SKR1` header.
    #[arg(long = "flags-hash", default_value = "default")]
    flags_hash: String,

    /// Also run `aquery --include_pruned_inputs` to attach the declared overlay for C++ Stale-Drift Widening.
    #[arg(long)]
    with_declared_overlay: bool,

    /// Skip `bazel query` metadata enrichment (tags, `manual`, `mq-barrier`, `.bzl` FileDeps).
    #[arg(long)]
    no_query_meta: bool,

    /// Repeatable extra Bazel flag passed to `bazel aquery` (e.g. `--bazel-arg=--config=rbe-verify`).
    #[arg(long = "bazel-arg", allow_hyphen_values = true)]
    bazel_args: Vec<String>,

    /// Output reverse-index format (`tgr1` collapsed target graph or legacy `skr1`).
    #[arg(long, value_enum, default_value_t = IndexFormatArg::Tgr1)]
    format: IndexFormatArg,

    /// Graph extraction engine (`aquery` by default for full multi-platform `manual` target
    /// compatibility; `cquery` for direct target-graph indexing without action streaming).
    #[arg(long, value_enum, default_value_t = IndexEngineArg::Aquery)]
    engine: IndexEngineArg,

    /// Zstd-compress the output (`rdeps.skr1.zst`).
    #[arg(long)]
    compress: bool,

    /// Opt into content-addressed Git tree SHA (`HEAD^{tree}`) baseline attribution so
    /// squash-merged commits sharing the same tree get an exact zero-drift hit even if the
    /// producing ephemeral commit is no longer in the clone.
    #[arg(long = "tree-sha")]
    tree_sha: bool,

    /// Fail with a non-zero exit code if clean, complete Git attribution cannot be verified
    /// before and after indexing (recommended for authoritative CI baseline publishing).
    #[arg(long = "require-clean-attribution")]
    require_clean_attribution: bool,

    /// Always run Bazel and rebuild the `TGR1` index even when the previous baseline passes
    /// the allowlist reuse check.
    #[arg(long = "force-rebuild")]
    force_rebuild: bool,

    /// Explicit previous `TGR1` index file (or `.git/mq/cache` directory) to inspect for
    /// allowlist reuse (defaults to `--output` or the active `--cache-dir` branch baseline).
    #[arg(long = "previous")]
    previous: Option<PathBuf>,

    /// Check the allowlist reuse gate only without running Bazel or writing files (exit 0 when
    /// reusable, non-zero when a rebuild is required).
    #[arg(long = "check-reuse-only")]
    check_reuse_only: bool,

    /// Optional Git commit/tree ref to evaluate in `--check-reuse-only` mode (reads Git ODB
    /// directly without requiring the ref to be checked out cleanly in the working tree).
    #[arg(long = "head")]
    head: Option<String>,
}

#[derive(clap::Args, Debug)]
struct CacheKeyArgs {
    /// Cache kind (`snapshot`, `stat`, or `tgr1`).
    #[arg(long, value_enum, default_value_t = CacheKeyKind::Snapshot)]
    kind: CacheKeyKind,

    /// Path to the Bazel workspace root (used to resolve `--tree` and nested workspace scope).
    #[arg(short = 'w', long = "workspacePath", default_value = ".")]
    workspace_path: PathBuf,

    /// Platform label or slug (e.g. `//:linux_x86_64` or `linux-x86_64`).
    #[arg(long, default_value = "default")]
    platform: String,

    /// Optional explicit flags/config hash (preferred for `tgr1` cache keys).
    #[arg(long = "flags-hash")]
    flags_hash: Option<String>,

    /// Git commit SHA or ref to embed in the key (auto-inferred from `GITHUB_SHA` when `--gha` is set).
    #[arg(long = "ref")]
    git_ref: Option<String>,

    /// GitHub Actions mode: auto-infer `--ref` from `GITHUB_SHA`.
    #[arg(long)]
    gha: bool,

    /// Resolve `--ref` to its verified Git root tree OID (`<ref>^{tree}`) and emit a `-tree-<oid>` key.
    #[arg(long)]
    tree: bool,
}

#[derive(clap::Args, Debug)]
struct InspectArgs {
    /// Snapshot or reverse-index file path (or `.git/mq/cache` directory).
    snapshot: PathBuf,

    /// Optional source file path to trace in a `TGR1` index (paired with `--explain-target`).
    #[arg(long = "explain-file")]
    explain_file: Option<String>,

    /// Optional target label to trace in a `TGR1` index (paired with `--explain-file`).
    #[arg(long = "explain-target")]
    explain_target: Option<String>,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    let filter = match cli.verbose {
        0 => "warn",
        1 => "info",
        _ => "debug",
    };
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new(filter)),
        )
        .with_writer(std::io::stderr)
        .init();

    match cli.command {
        Commands::GenerateHashes(args) => run_generate_hashes(args),
        Commands::GetImpactedTargets(args) => run_get_impacted_targets(args),
        Commands::Rdeps(args) => run_rdeps(args),
        Commands::Diff(args) => cli_diff::run_diff(args),
        Commands::MqImpact(args) => run_mq_impact(args),
        Commands::IndexSkr1(args) => run_index_skr1(args),
        Commands::CacheKey(args) => run_cache_key(args),
        Commands::Inspect(args) => run_inspect(args),
    }
}

fn run_generate_hashes(args: GenerateHashesArgs) -> Result<()> {
    let GenerateHashesArgs {
        output,
        workspace_path,
        bazel_path,
        query,
        cquery,
        platforms,
        universe_scope,
        cache,
        format,
        mut seed_filepaths,
        no_default_seeds,
        include_all_targets,
        keep_going,
        noimplicit_deps,
        upload_url,
        no_upload,
        startup_flags,
        command_flags,
        tree_sha,
        require_clean_attribution,
    } = args;
    let t0 = Instant::now();
    let extra_seed_paths = seed_filepaths.clone();
    if !no_default_seeds {
        seed_filepaths.extend(discover_global_seeds(&workspace_path).paths);
    }
    let pre_attr = capture_clean_attribution(&workspace_path, tree_sha);
    if require_clean_attribution && pre_attr.is_none() {
        anyhow::bail!(
            "--require-clean-attribution failed before hashing: workspace `{}` is dirty, sparse, or non-Git",
            workspace_path.display()
        );
    }
    let snap_flags_hash = snapshot_flags_fingerprint_full(
        &workspace_path,
        cquery,
        platforms.as_deref(),
        &SnapshotAnalysisOptions {
            universe_scope: universe_scope.as_deref(),
            startup_flags: &startup_flags,
            command_flags: &command_flags,
            noimplicit_deps,
            no_default_seeds,
            include_all_targets,
            extra_seed_paths: &extra_seed_paths,
        },
    );
    let query_for_prov = query.clone();
    let opts = BazelQueryOptions {
        bazel_bin: bazel_path,
        workspace_path: workspace_path.clone(),
        query_expression: query,
        mode: if cquery {
            QueryMode::Cquery
        } else {
            QueryMode::Query
        },
        platforms,
        universe_scope,
        startup_flags,
        command_flags,
        keep_going,
        noimplicit_deps,
        metadata_only: false,
    };
    let graph = query_build_graph(&opts)?;
    let hashes = compute_graph_hashes(
        &graph,
        &HashConfig {
            seed_filepaths,
            workspace_root: Some(workspace_path.clone()),
            bzlmod_digests: None,
            cache_path: cache,
        },
    )?;
    let base_sha = verify_clean_attribution_stable(&workspace_path, pre_attr.as_deref(), tree_sha);
    let workspace_clean = !base_sha.is_empty();
    if require_clean_attribution && (!workspace_clean || graph.partial_keep_going) {
        anyhow::bail!(
            "--require-clean-attribution failed after hashing: workspace_clean={workspace_clean}, partial_keep_going={}",
            graph.partial_keep_going
        );
    }
    let mut snapshot = Snapshot::from_graph(&graph, &hashes, !include_all_targets);
    snapshot.provenance = Some(SnapshotProvenance {
        base_sha,
        query_expr: query_for_prov,
        flags_hash: snap_flags_hash,
        workspace_clean,
        partial_keep_going: graph.partial_keep_going,
    });
    snapshot
        .write_to_path_atomic(&output, format.into())
        .with_context(|| format!("failed to write snapshot to {}", output.display()))?;

    info!(
        targets = snapshot.entries.len(),
        files_hashed = hashes.files_hashed,
        files_cached = hashes.files_cached,
        elapsed_ms = t0.elapsed().as_millis(),
        "wrote target hash snapshot"
    );

    if !no_upload {
        if let Some(url) = upload_url {
            upload_snapshot_to_url(&output, &url)?;
            info!(url = %url, "uploaded target hash snapshot");
        }
    }
    Ok(())
}

fn run_get_impacted_targets(args: GetImpactedTargetsArgs) -> Result<()> {
    let GetImpactedTargetsArgs {
        starting_hashes,
        final_hashes,
        output,
        rule_classes,
        include_tags,
        mut exclude_tags,
        include_manual,
        json,
    } = args;
    let t0 = Instant::now();
    let s1 = Snapshot::read_from_path(&starting_hashes)
        .with_context(|| format!("failed to read {}", starting_hashes.display()))?;
    let s2 = Snapshot::read_from_path(&final_hashes)
        .with_context(|| format!("failed to read {}", final_hashes.display()))?;

    // Only apply the implicit default `manual` tag exclusion when both snapshots carry
    // target metadata (so metadata-less `bazel-diff`-compatible JSON snapshots work out
    // of the box, while explicit `--exclude-tag` / `--rule-class` / `--include-tag`
    // flags still fail closed with `MissingSnapshotMetadata`).
    let both_have_metadata = s1.has_metadata && s2.has_metadata;
    if both_have_metadata && !include_manual && !exclude_tags.iter().any(|t| t == "manual") {
        exclude_tags.push("manual".to_string());
    }

    let filter = DiffFilter {
        target_kinds: if both_have_metadata {
            vec![TargetKind::Rule]
        } else {
            Vec::new()
        },
        rule_classes,
        include_tags,
        exclude_tags,
        allow_manual_labels: Default::default(),
    };
    let diff = try_diff_snapshots(&s1, &s2, &filter)
        .context("snapshot merge-diff failed validation")?;
    info!(
        added = diff.added.len(),
        modified = diff.modified.len(),
        removed = diff.removed.len(),
        elapsed_ms = t0.elapsed().as_millis(),
        "computed impacted targets"
    );

    let rendered = if json {
        serde_json::to_string_pretty(&serde_json::json!({
            "added": diff.added,
            "modified": diff.modified,
            "removed": diff.removed,
        }))?
    } else {
        diff.impacted().join("\n")
    };

    if let Some(out_path) = output {
        bazel_delta::fs_atomic::write_atomic_bytes(&out_path, format!("{rendered}\n").as_bytes())?;
    } else if !rendered.is_empty() {
        println!("{rendered}");
    }
    Ok(())
}

fn run_rdeps(args: RdepsArgs) -> Result<()> {
    let RdepsArgs {
        workspace_path,
        bazel_path,
        query,
        mut changed_files,
        git_base,
        git_head,
        exclude_tags,
        include_suites,
    } = args;
    let seeds = discover_global_seeds(&workspace_path);
    let mut full_rebuild = false;
    if let Some(base) = git_base {
        let frozen_base = resolve_git_object(&workspace_path, &base)
            .ok_or_else(|| anyhow::anyhow!("failed to resolve verified Git base revision `{base}`"))?
            .oid;
        let frozen_head = match git_head.as_deref() {
            Some(h) if h.trim().is_empty() => anyhow::bail!("explicit --git-head must not be empty"),
            Some(h) => Some(
                resolve_git_object(&workspace_path, h)
                    .ok_or_else(|| anyhow::anyhow!("failed to resolve verified Git head revision `{h}`"))?
                    .oid,
            ),
            None => None,
        };
        let rev =
            observe_git_revision_state(&workspace_path, Some(&frozen_base), frozen_head.as_deref());
        let (raw, gitlinks) =
            git_name_status_with_gitlinks(&workspace_path, &frozen_base, frozen_head.as_deref())?;
        let canon = canonicalize_file_changes(&raw)?;
        if !gitlinks.is_empty()
            || (frozen_head.is_some() && !rev.head_matches_checkout && !canon.is_empty())
        {
            full_rebuild = true;
        }
        changed_files.extend(canon.into_iter().map(|c| c.path.as_str().to_owned()));
    }
    let opts = BazelQueryOptions {
        bazel_bin: bazel_path,
        workspace_path,
        query_expression: query,
        ..Default::default()
    };
    let graph = query_build_graph(&opts)?;
    let suite_member_ids = graph.expand_suites(&include_suites);
    let suite_member_labels: rustc_hash::FxHashSet<String> = suite_member_ids
        .iter()
        .map(|&id| graph.label_of(id).to_owned())
        .collect();
    let impacted = if full_rebuild
        || changed_files.iter().any(|f| {
            let norm = bazel_delta::label::posix_path(f);
            let norm = norm.trim_start_matches("./");
            tcb::is_root_global(norm, &seeds.posix_paths)
        })
    {
        (0..graph.nodes.len()).map(|i| NodeId(i as u32)).collect()
    } else {
        let mut seed_nodes = Vec::new();
        for f in &changed_files {
            let norm = bazel_delta::label::posix_path(f);
            let norm = norm.trim_start_matches("./");
            seed_nodes.extend(graph.source_nodes_for_path(norm));
            if let Some(pkg) = build_file_package(norm) {
                seed_nodes.extend(graph.rules_in_package(pkg));
            }
        }
        graph.reverse_deps(&seed_nodes)
    };
    let allow_manual = |lbl: &str| suite_member_labels.contains(lbl);
    let tcb_filter = TargetFilter {
        rule_classes: &[],
        include_tags: &[],
        exclude_tags: &exclude_tags,
        allow_manual_label: &allow_manual,
        drop_test_suites: false,
    };
    let mut labels: Vec<&str> = impacted
        .into_iter()
        .filter_map(|id| {
            let node = &graph.nodes[id.0 as usize];
            if node.kind != TargetKind::Rule {
                return None;
            }
            let label = graph.label_of(id);
            let rc = node
                .rule_class
                .map(|s| graph.interner.resolve(s))
                .unwrap_or("");
            let tags: Vec<String> = node
                .tags
                .iter()
                .map(|&t| graph.interner.resolve(t).to_owned())
                .collect();
            target_matches_filter(label, rc, &tags, &tcb_filter).then_some(label)
        })
        .collect();
    labels.sort_unstable();
    for l in labels {
        println!("{l}");
    }
    Ok(())
}

fn run_mq_impact(args: MqImpactArgs) -> Result<()> {
    let MqImpactArgs {
        workspace_path,
        bazel_path,
        query,
        universe,
        always_verify,
        exclude_affected,
        barrier_paths,
        skr1,
        flags_hash,
    } = args;
    let t0 = Instant::now();
    let req: ImpactRequest = serde_json::from_reader(std::io::stdin())
        .context("failed to parse git-mq ImpactRequest JSON from stdin")?;
    if req.schema_version != 1 {
        anyhow::bail!(
            "unsupported ImpactRequest schema_version {}; expected 1",
            req.schema_version
        );
    }
    let cfg = MqImpactConfig {
        universe: if universe.is_empty() {
            vec!["//...".to_string()]
        } else {
            universe
        },
        always_verify,
        exclude_affected,
        barrier_paths,
        query_expression: query,
    };

    let skr1_candidates: Vec<PathBuf> = if let Some(p) = skr1 {
        let all = resolve_all_skr1_paths(&p);
        if all.is_empty() { vec![p] } else { all }
    } else {
        cli_diff::discover_mq_skr1_candidates(&workspace_path)
    };
    let mut skr1_resp = None;
    if !skr1_candidates.is_empty() {
        // Overlap Git worktree/cleanliness/OID observation with loading the primary TGR1 index!
        let (git_ctx, mut first_idx_slot) = std::thread::scope(|s| {
            let h_git = s.spawn(|| PrecheckedMqGit::observe(&workspace_path, &req.base_sha));
            let h_idx = s.spawn(|| ReverseIndex::read_from_path(&skr1_candidates[0]).ok());
            let g = h_git
                .join()
                .unwrap_or_else(|_| PrecheckedMqGit::observe(&workspace_path, &req.base_sha));
            let idx = h_idx.join().ok().flatten();
            (g, idx)
        });
        let effective_flags_hash = resolve_expected_index_flags_with_scope(
            &git_ctx.workspace_scope(),
            flags_hash,
            std::env::var("MQ_SKR1_FLAGS_HASH").ok(),
            None,
        );
        for (cand_i, p) in skr1_candidates.iter().enumerate() {
            let idx = if cand_i == 0 {
                let Some(idx) = first_idx_slot.take() else {
                    continue;
                };
                idx
            } else {
                let Ok(idx) = ReverseIndex::read_from_path(p) else {
                    continue;
                };
                idx
            };
            match evaluate_mq_batch_tgr1_with_git(
                &idx.index,
                &workspace_path,
                &req.base_sha,
                &cfg,
                &req.changes,
                effective_flags_hash.as_deref(),
                &git_ctx,
            ) {
                Ok(results) => {
                    info!(
                        items = results.len(),
                        elapsed_us = t0.elapsed().as_micros(),
                        format = idx.format_name(),
                        skr1 = %p.display(),
                        "computed git-mq batch impact via reverse index (0 Bazel calls)"
                    );
                    skr1_resp = Some(ImpactResponse {
                        schema_version: 1,
                        results,
                    });
                    break;
                }
                Err(err) => {
                    info!(
                        skr1 = %p.display(),
                        format = idx.format_name(),
                        reason = %err,
                        "reverse-index mq-impact candidate fell back"
                    );
                }
            }
        }
    }
    let resp = match skr1_resp {
        Some(r) => r,
        None => {
            let r = query_mq_impact(&bazel_path, &workspace_path, &cfg, &req)?;
            info!(
                items = r.results.len(),
                elapsed_ms = t0.elapsed().as_millis(),
                "computed git-mq batch impact via Bazel query"
            );
            r
        }
    };
    println!("{}", serde_json::to_string(&resp)?);
    Ok(())
}

fn run_index_skr1(args: IndexSkr1Args) -> Result<()> {
    let IndexSkr1Args {
        workspace_path,
        bazel_path,
        query,
        output,
        cache_dir,
        branch,
        flags_hash,
        with_declared_overlay,
        no_query_meta,
        bazel_args,
        format,
        engine,
        compress,
        tree_sha,
        require_clean_attribution,
        force_rebuild,
        previous,
        check_reuse_only,
        head,
    } = args;
    let t0 = Instant::now();
    if flags_hash.trim().is_empty() {
        anyhow::bail!("--flags-hash must not be empty");
    }
    if head.is_some() && !check_reuse_only {
        anyhow::bail!("--head is only supported with --check-reuse-only");
    }
    let effective_flags_hash =
        index_flags_fingerprint_for_workspace(&workspace_path, &flags_hash, &bazel_args);
    let effective_cache_dir: Option<PathBuf> = if let Some(ref dir) = cache_dir {
        Some(dir.clone())
    } else if output.is_none() {
        Some(
            cli_diff::discover_mq_cache_dir(&workspace_path)
                .unwrap_or_else(|| workspace_path.join(".git/mq/cache")),
        )
    } else {
        None
    };

    if check_reuse_only {
        let target_oid = if let Some(ref h) = head {
            let resolved = resolve_git_object(&workspace_path, h)
                .ok_or_else(|| anyhow::anyhow!("cannot resolve --head `{h}` in Git ODB"))?;
            if tree_sha { resolved.tree_oid } else { resolved.oid }
        } else {
            capture_clean_attribution(&workspace_path, tree_sha).ok_or_else(|| {
                anyhow::anyhow!(
                    "allowlist reuse check failed: workspace `{}` is dirty, sparse, or non-Git",
                    workspace_path.display()
                )
            })?
        };
        let reused = try_reuse_previous_tgr1(
            &workspace_path,
            &target_oid,
            &effective_flags_hash,
            &query,
            no_query_meta,
            &branch,
            compress,
            previous.as_deref(),
            output.as_deref(),
            effective_cache_dir.as_deref(),
            true,
            t0,
        )?;
        if reused {
            return Ok(());
        }
        anyhow::bail!("allowlist reuse check requires a full index rebuild");
    }

    let pre_attr = capture_clean_attribution(&workspace_path, tree_sha);
    if require_clean_attribution && pre_attr.is_none() {
        anyhow::bail!(
            "--require-clean-attribution failed before indexing: workspace `{}` is dirty, sparse, or non-Git",
            workspace_path.display()
        );
    }
    let baseline_sha = if let Some(ref oid) = pre_attr {
        oid.clone()
    } else {
        tracing::warn!(
            workspace = %workspace_path.display(),
            "workspace is dirty, sparse, or non-Git during index-skr1; refusing clean SHA attribution"
        );
        String::new()
    };

    if !force_rebuild
        && let Some(ref current_oid) = pre_attr
        && try_reuse_previous_tgr1(
            &workspace_path,
            current_oid,
            &effective_flags_hash,
            &query,
            no_query_meta,
            &branch,
            compress,
            previous.as_deref(),
            output.as_deref(),
            effective_cache_dir.as_deref(),
            false,
            t0,
        )?
    {
        return Ok(());
    }

    let effective_engine = if with_declared_overlay {
        IndexEngineArg::Aquery
    } else {
        engine
    };
    let deps_expr = if query.contains("deps(") || query.contains("filter(") {
        query.clone()
    } else {
        format!("deps({query})")
    };
    let query_flags: Vec<String> = bazel_args
        .iter()
        .filter(|f| {
            f.starts_with("--lockfile_mode")
                || f.starts_with("--repo_env")
                || f.starts_with("--override_module")
                || f.starts_with("--enable_bzlmod")
                || f.starts_with("--noenable_bzlmod")
                || f.starts_with("--deleted_packages")
                || f.starts_with("--package_path")
                || f.starts_with("--incompatible_")
                || f.starts_with("--noincompatible_")
        })
        .cloned()
        .collect();

    let tgr1 = match effective_engine {
        IndexEngineArg::Cquery => {
            let cquery_opts = BazelQueryOptions {
                bazel_bin: bazel_path.clone(),
                workspace_path: workspace_path.clone(),
                query_expression: deps_expr,
                mode: QueryMode::Cquery,
                command_flags: bazel_args.clone(),
                metadata_only: true,
                ..Default::default()
            };
            let cquery_graph = query_build_graph(&cquery_opts)?;
            let buildfiles_graph = if no_query_meta {
                None
            } else {
                let bf_opts = BazelQueryOptions {
                    bazel_bin: bazel_path.clone(),
                    workspace_path: workspace_path.clone(),
                    query_expression: format!("buildfiles({query})"),
                    mode: QueryMode::Query,
                    command_flags: query_flags,
                    metadata_only: true,
                    ..Default::default()
                };
                Some(query_build_graph(&bf_opts)?)
            };
            let verified_sha =
                verify_clean_attribution_stable(&workspace_path, pre_attr.as_deref(), tree_sha);
            if require_clean_attribution
                && (verified_sha.is_empty()
                    || cquery_graph.partial_keep_going
                    || buildfiles_graph.as_ref().is_some_and(|g| g.partial_keep_going))
            {
                anyhow::bail!(
                    "--require-clean-attribution failed after indexing: workspace became dirty, moved HEAD, or query was partial"
                );
            }
            Tgr1Index::from_cquery_graph(
                &cquery_graph,
                buildfiles_graph.as_ref(),
                Some(&workspace_path),
                verified_sha,
                effective_flags_hash,
                is_workspace_complete_query(&query),
            )
        }
        IndexEngineArg::Aquery => {
            let mut aquery_idx = query_action_index(
                &bazel_path,
                &workspace_path,
                &deps_expr,
                !with_declared_overlay,
                &bazel_args,
                &baseline_sha,
                &effective_flags_hash,
            )?;
            if with_declared_overlay {
                let declared = query_action_index(
                    &bazel_path,
                    &workspace_path,
                    &deps_expr,
                    true,
                    &bazel_args,
                    &baseline_sha,
                    &effective_flags_hash,
                )?;
                aquery_idx.attach_declared_overlay(&declared);
            }
            let query_graph = if no_query_meta {
                None
            } else {
                let q_expr = if query.contains("//...") && !query.contains("//...:*") {
                    query.replace("//...", "//...:*")
                } else {
                    query.clone()
                };
                let qopts = BazelQueryOptions {
                    bazel_bin: bazel_path.clone(),
                    workspace_path: workspace_path.clone(),
                    query_expression: q_expr,
                    mode: QueryMode::Query,
                    command_flags: query_flags,
                    metadata_only: true,
                    ..Default::default()
                };
                Some(query_build_graph(&qopts)?)
            };
            let mut skr1 = Skr1Index::from_action_index(&aquery_idx, query_graph.as_ref());
            skr1.baseline_sha =
                verify_clean_attribution_stable(&workspace_path, pre_attr.as_deref(), tree_sha);
            if require_clean_attribution
                && (skr1.baseline_sha.is_empty()
                    || query_graph.as_ref().is_some_and(|g| g.partial_keep_going))
            {
                anyhow::bail!(
                    "--require-clean-attribution failed after indexing: workspace became dirty, moved HEAD, or query was partial"
                );
            }
            if is_workspace_complete_query(&query) {
                skr1.feature_flags |= FEAT_WORKSPACE_COMPLETE;
            }
            Tgr1Index::from_skr1(&skr1)
        }
    };
    if matches!(format, IndexFormatArg::Skr1) {
        tracing::warn!("--format skr1 is retired; writing TGR1 v1 index instead");
    }
    if let Some(ref out_path) = output {
        write_tgr1_atomic(&tgr1, out_path, compress)?;
        println!("{}", out_path.display());
    }
    if let Some(ref dir) = effective_cache_dir {
        let published = publish_baseline_tgr1(dir, &branch, &tgr1, compress)?;
        println!("{}", published.display());
    }
    info!(
        engine = ?effective_engine,
        targets = tgr1.targets().len(),
        rdeps_edges = tgr1.target_rdeps().edges.len(),
        files = tgr1.file_paths().len(),
        ext_repos = tgr1.ext_repo_names().len(),
        elapsed_ms = t0.elapsed().as_millis(),
        "indexed TGR1 collapsed target baseline"
    );
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn try_reuse_previous_tgr1(
    workspace_path: &Path,
    current_oid: &str,
    effective_flags_hash: &str,
    query: &str,
    no_query_meta: bool,
    branch: &str,
    compress: bool,
    previous: Option<&Path>,
    output: Option<&Path>,
    effective_cache_dir: Option<&Path>,
    check_only: bool,
    t0: Instant,
) -> Result<bool> {
    let cand_path = if let Some(prev_arg) = previous {
        match resolve_skr1_path(prev_arg) {
            Ok(p) => p,
            Err(err) => {
                info!(
                    previous = %prev_arg.display(),
                    reason = %err,
                    "allowlist reuse gate: previous index not found; rebuilding"
                );
                return Ok(false);
            }
        }
    } else if let Some(out_path) = output
        && out_path.is_file()
    {
        out_path.to_path_buf()
    } else if let Some(cache_dir) = effective_cache_dir
        && let Some(latest) =
            resolve_latest_baseline_for_branch(cache_dir, branch, effective_flags_hash)
    {
        latest
    } else {
        info!("allowlist reuse gate: no previous baseline found; rebuilding");
        return Ok(false);
    };

    let prev = match ReverseIndex::read_from_path(&cand_path) {
        Ok(rev) => rev,
        Err(err) => {
            info!(
                previous = %cand_path.display(),
                reason = %err,
                "allowlist reuse gate: previous index unreadable; rebuilding"
            );
            return Ok(false);
        }
    };

    let Some(current_obj) = resolve_git_object(workspace_path, current_oid) else {
        return Ok(false);
    };
    let Some(stored_obj) = resolve_stored_git_object(workspace_path, prev.baseline_sha()) else {
        info!(
            baseline_sha = prev.baseline_sha(),
            "allowlist reuse gate: stored baseline OID absent or non-canonical; rebuilding"
        );
        return Ok(false);
    };
    if stored_obj.kind != current_obj.kind {
        info!(
            stored_kind = ?stored_obj.kind,
            current_kind = ?current_obj.kind,
            "allowlist reuse gate: baseline OID kind mismatch (commit vs tree); rebuilding"
        );
        return Ok(false);
    }

    let drift_owned = if stored_obj.oid == current_obj.oid {
        Some(Vec::new())
    } else {
        match git_name_status_with_gitlinks(workspace_path, &stored_obj.oid, Some(&current_obj.oid))
        {
            Ok((raw_changes, gitlinks)) if gitlinks.is_empty() => {
                canonicalize_file_changes(&raw_changes).ok()
            }
            _ => None,
        }
    };
    let drift = match drift_owned.as_deref() {
        Some(slice) => DriftInput::Available(slice),
        None => DriftInput::Unavailable,
    };

    let seeds = discover_global_seeds(workspace_path);
    let mut extra_globs = seeds.posix_paths;
    // Require `MODULE.bazel.lock` to be tracked in Git at `current_obj.oid` (not an untracked
    // `.gitignore`d leftover) whenever `MODULE.bazel` exists at `current_obj.oid`.
    let has_module_at_oid = matches!(
        read_file_at_ref(workspace_path, &current_obj.oid, "MODULE.bazel"),
        Ok(Some(_))
    );
    let lockfile_proven = if has_module_at_oid {
        match read_file_at_ref(workspace_path, &current_obj.oid, "MODULE.bazel.lock") {
            Ok(Some(bytes)) => match BzlmodDigests::try_from_lockfile_bytes(&bytes) {
                Ok(digests) => {
                    for p in digests.recorded_file_paths {
                        extra_globs.push(p);
                    }
                    true
                }
                Err(_) => false,
            },
            _ => false,
        }
    } else {
        true
    };
    let decision = prev.index.check_allowlist_reuse(&Tgr1ReuseRequest {
        current_oid: &current_obj.oid,
        expected_flags_hash: effective_flags_hash,
        require_workspace_complete: is_workspace_complete_query(query),
        require_query_meta: !no_query_meta,
        lockfile_proven,
        drift,
        extra_full_globs: &extra_globs,
    });

    match decision {
        Tgr1ReuseDecision::ExactHit | Tgr1ReuseDecision::AllowlistSkip { .. } => {
            if check_only {
                println!("{}", cand_path.display());
            } else {
                let cand_canon = std::fs::canonicalize(&cand_path).ok();
                if let Some(out_path) = output {
                    let same_file = cand_canon.is_some()
                        && std::fs::canonicalize(out_path).ok() == cand_canon;
                    if !same_file {
                        write_tgr1_atomic(&prev.index, out_path, compress)?;
                    }
                    println!("{}", out_path.display());
                }
                if let Some(dir) = effective_cache_dir {
                    let existing_latest =
                        resolve_latest_baseline_for_branch(dir, branch, effective_flags_hash);
                    let already_active = cand_canon.is_some()
                        && existing_latest
                            .as_deref()
                            .and_then(|p| std::fs::canonicalize(p).ok())
                            == cand_canon;
                    if already_active {
                        println!("{}", cand_path.display());
                    } else {
                        let published = publish_baseline_tgr1(dir, branch, &prev.index, compress)?;
                        println!("{}", published.display());
                    }
                }
            }
            info!(
                decision = ?decision,
                baseline_sha = prev.baseline_sha(),
                current_oid = %current_obj.oid,
                elapsed_ms = t0.elapsed().as_millis(),
                "reused existing TGR1 baseline via allowlist skip gate (0 Bazel calls)"
            );
            Ok(true)
        }
        Tgr1ReuseDecision::Rebuild(reason) => {
            info!(
                reason = %reason,
                baseline_sha = prev.baseline_sha(),
                current_oid = %current_obj.oid,
                "allowlist reuse gate requested full index-skr1 rebuild"
            );
            Ok(false)
        }
    }
}

fn run_cache_key(args: CacheKeyArgs) -> Result<()> {
    let CacheKeyArgs {
        kind,
        workspace_path,
        platform,
        flags_hash,
        git_ref,
        gha,
        tree,
    } = args;
    let ver = env!("CARGO_PKG_VERSION");
    let resolved_ref = match git_ref {
        Some(r) => r,
        None if gha => std::env::var("GITHUB_SHA")
            .context("--gha requires --ref or GITHUB_SHA")?,
        // Portable uppercase `HEAD` for `--tree` (case-sensitive filesystems reject `head`);
        // preserve legacy literal `"head"` suffix for non-tree string formatting.
        None if tree => "HEAD".to_string(),
        None => "head".to_string(),
    };
    let sanitize = |raw: &str| -> String {
        raw.trim_start_matches("//")
            .trim_start_matches(':')
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                    c
                } else {
                    '-'
                }
            })
            .collect()
    };
    let raw_cfg = flags_hash.as_deref().unwrap_or(&platform);
    let mut h = blake3::Hasher::new();
    h.update(b"CACHE_KEY_V1\0");
    h.update(&(raw_cfg.len() as u64).to_le_bytes());
    h.update(raw_cfg.as_bytes());
    let scope_tag = match git_workspace_scope(&workspace_path) {
        WorkspaceScope::Root | WorkspaceScope::NotGit => None,
        WorkspaceScope::Nested(prefix) => {
            h.update(b"NESTED\0");
            h.update(&(prefix.len() as u64).to_le_bytes());
            h.update(prefix.as_bytes());
            Some(prefix)
        }
        WorkspaceScope::Invalid(reason) => {
            anyhow::bail!("cannot compute cache key for invalid Git workspace scope: {reason}");
        }
    };
    let cfg_digest = h.finalize().to_hex();
    let base_slug = sanitize(raw_cfg);
    let cfg_slug = if scope_tag.is_some()
        || raw_cfg
            .trim_start_matches("//")
            .trim_start_matches(':')
            .chars()
            .any(|c| !(c.is_ascii_alphanumeric() || c == '-' || c == '_'))
    {
        format!("{base_slug}-{}", &cfg_digest.as_str()[..12])
    } else {
        base_slug
    };
    let (prefix, schema) = match kind {
        CacheKeyKind::Snapshot => ("snap", "bdlt4"),
        CacheKeyKind::Stat => ("stat", "bdlc3"),
        CacheKeyKind::Tgr1 => ("tgr1", "tgr1v1"),
    };
    if tree {
        let tree_oid = git_tree_sha(&workspace_path, &resolved_ref).with_context(|| {
            format!(
                "failed to resolve verified Git tree OID for `{resolved_ref}` in `{}`",
                workspace_path.display()
            )
        })?;
        println!("bazel-delta-{prefix}-{ver}-{schema}-{cfg_slug}-tree-{tree_oid}");
    } else {
        println!("bazel-delta-{prefix}-{ver}-{schema}-{cfg_slug}-{resolved_ref}");
    }
    Ok(())
}

fn run_inspect(args: InspectArgs) -> Result<()> {
    let InspectArgs {
        snapshot,
        explain_file,
        explain_target,
    } = args;
    if let Ok(rev) = ReverseIndex::read_from_path(&snapshot) {
        let t = &rev.index;
        let fmt_label = match rev.source_format {
            IndexWireFormat::Tgr1 => "TGR1 v1",
            IndexWireFormat::Skr1 => "SKR1 v2 -> TGR1 v1",
        };
        println!("Reverse Index: {} ({fmt_label})", snapshot.display());
        println!("Baseline SHA:  {}", t.baseline_sha());
        println!("Flags hash:    {}", t.flags_hash());
        println!("Features:      0x{:02x}", t.feature_flags());
        println!("Packages:      {}", t.packages().len());
        println!("Targets:       {}", t.targets().len());
        println!("Target edges:  {}", t.target_rdeps().edges.len());
        println!("Pruned edges:  {}", t.pruned_rdeps().edges.len());
        println!("Files:         {}", t.file_paths().len());
        println!("FileDeps:      {}", t.file_dep_paths().len());
        println!("DirDeps:       {}", t.dir_paths().len());
        println!("ExtRepos:      {}", t.ext_repo_names().len());
        if let (Some(f), Some(tgt)) = (explain_file.as_deref(), explain_target.as_deref()) {
            match t.explain_path(f, tgt) {
                Some(chain) => println!("Explain:       {}", chain.join(" -> ")),
                None => println!("Explain:       no collapsed path from `{f}` to `{tgt}`"),
            }
        }
    } else {
        let snap = Snapshot::read_from_path(&snapshot)?;
        let rules = snap
            .entries
            .iter()
            .filter(|e| e.kind == TargetKind::Rule)
            .count();
        println!("Snapshot: {}", snapshot.display());
        println!("Total targets: {}", snap.entries.len());
        println!("Rule targets:  {rules}");
    }
    Ok(())
}

fn upload_snapshot_to_url(path: &std::path::Path, url: &str) -> Result<()> {
    let mut cmd = std::process::Command::new("curl");
    cmd.args(["-fsSL", "-T"]).arg(path);
    if let Ok(hdr) = std::env::var("BAZEL_DELTA_UPLOAD_HEADER") {
        if !hdr.trim().is_empty() {
            cmd.args(["-H", &hdr]);
        }
    }
    cmd.arg(url);
    let status = cmd
        .status()
        .with_context(|| format!("failed to spawn curl to upload snapshot to `{url}`"))?;
    if !status.success() {
        anyhow::bail!("snapshot upload to `{url}` failed with status {status}");
    }
    Ok(())
}
