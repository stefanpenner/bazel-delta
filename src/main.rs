use std::path::PathBuf;
use std::time::Instant;

use anyhow::{Context, Result};
use clap::{Parser, Subcommand, ValueEnum};
use tracing::info;

use bazel_delta::aquery::query_action_index;
use bazel_delta::bazel::{BazelQueryOptions, QueryMode, discover_default_seeds, query_build_graph};
use bazel_delta::bzlmod::build_external_pushdown_query;
use bazel_delta::git;
use bazel_delta::glob::matches_glob;
use bazel_delta::graph::{NodeId, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::label::parse_label;
use bazel_delta::mq_impact::{
    ImpactRequest, ImpactResponse, MqImpactConfig, build_file_package, run_mq_impact,
};
use bazel_delta::skr1::{
    FEAT_WORKSPACE_COMPLETE, ReverseIndex, Skr1Index, canonicalize_file_changes, git_name_status,
    publish_baseline_skr1, publish_baseline_tgr1, resolve_all_skr1_paths, write_tgr1_atomic,
};
use bazel_delta::snapshot::{
    DiffFilter, Snapshot, SnapshotFormat, SnapshotProvenance, try_diff_snapshots,
};
use bazel_delta::tcb::{
    self, ChangeKind, DriftInput, LockChange, Skr1EvalRequest, Skr1RawOutcome, TargetFilter,
    eval_skr1_raw, full_rebuild_patterns, target_matches_filter,
};
use bazel_delta::tgr1::{TGR1_TARGET_IS_MANUAL, Tgr1EvalRequest, Tgr1Index};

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

#[derive(Clone, Copy, ValueEnum)]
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

#[derive(Clone, Copy, ValueEnum)]
enum IndexFormatArg {
    /// Collapsed target reverse graph (`TGR1` v1 — ~50x smaller, <2 ms lookup).
    Tgr1,
    /// Full action/DepSetOfFiles reverse index (`SKR1` v2 — legacy).
    Skr1,
}

#[derive(Clone, Copy, ValueEnum)]
enum CacheKeyKind {
    Snapshot,
    Stat,
}

#[derive(Subcommand)]
enum Commands {
    /// Generate BLAKE3 Merkle-DAG target hashes for the current workspace state.
    GenerateHashes {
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
    },

    /// Compute impacted targets by diffing two hash snapshots.
    GetImpactedTargets {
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
    },

    /// Fast single-query reverse-dependency target determinator from changed files or a git ref.
    Rdeps {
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
    },

    /// Git-aware PR target determinator: diffs HEAD (or working tree) against `--base <ref>`,
    /// narrows changed files + changed `MODULE.bazel.lock` external repos, and returns impacted targets.
    Diff {
        /// Git base ref to diff against (e.g. `origin/main` or `HEAD~1`).
        /// Auto-inferred from `GITHUB_BASE_REF` when `--gha` is set, or `MQ_BASE_SHA` when `--git-mq` is set.
        #[arg(long)]
        base: Option<String>,

        /// Optional git head ref (defaults to working tree, `HEAD` when `--gha` is set,
        /// or `MQ_HEAD_SHA` / `HEAD` when `--git-mq` is set).
        #[arg(long)]
        head: Option<String>,

        /// GitHub Actions mode: auto-infer `--base`/`--head` from GitHub Actions env vars.
        #[arg(long)]
        gha: bool,

        /// `git-mq` mode: auto-infer `--base`, `--head`, `--base-snapshot`, and
        /// `--write-head-snapshot` from `MQ_BASE_SHA`, `MQ_HEAD_SHA`, and
        /// `MQ_BASE_LOCAL_BLOB_DIR`/`MQ_HEAD_LOCAL_BLOB_DIR` (or `MQ_LOCAL_BLOB_DIR` / `MQ_SNAPSHOT_DIR`).
        #[arg(long = "git-mq")]
        git_mq: bool,

        /// Path to the Bazel workspace root.
        #[arg(short = 'w', long = "workspacePath", default_value = ".")]
        workspace_path: PathBuf,

        /// Path to the bazel binary.
        #[arg(short = 'b', long = "bazelPath", default_value = "bazel")]
        bazel_path: String,

        /// Bazel query expression for the target universe.
        #[arg(short = 'q', long, default_value = "//...:*")]
        query: String,

        /// Use `bazel cquery` (configuration & platform-aware `select()` resolution).
        #[arg(long)]
        cquery: bool,

        /// Target platform label for `--cquery`.
        #[arg(long)]
        platforms: Option<String>,

        /// Filter by rule class (supports leading/trailing `*`, e.g. `*_test`).
        #[arg(long = "rule-class", value_delimiter = ',')]
        rule_classes: Vec<String>,

        /// Exclude targets with any of these tags (e.g. `manual`).
        #[arg(long = "exclude-tag", value_delimiter = ',')]
        exclude_tags: Vec<String>,

        /// Optional base snapshot path or HTTP(S) URL loaded concurrently while Bazel runs.
        #[arg(long = "base-snapshot")]
        base_snapshot: Option<String>,

        /// Atomically write the HEAD `.bdlt` snapshot from this same Bazel query to `<path>`.
        #[arg(long = "write-head-snapshot")]
        write_head_snapshot: Option<PathBuf>,

        /// Write sorted, deduplicated affected target labels (one per line) to `<path>`
        /// for `bazel test --target_pattern_file=<path>`.
        #[arg(long = "target-pattern-file")]
        target_pattern_file: Option<PathBuf>,

        /// Repeatable glob: if any changed file in the Git diff matches, emit `//...`
        /// and set `full_rebuild: true` in `--json` output.
        #[arg(long = "full-if")]
        full_if: Vec<String>,

        /// Include targets tagged `manual` (excluded by default to match Bazel `//...` semantics).
        #[arg(long)]
        include_manual: bool,

        /// Repeatable `test_suite` label(s) (e.g. `//rbe:verify_matrix`) whose transitive member
        /// targets bypass default `manual` exclusion so only affected suite members are returned.
        #[arg(long = "include-suite")]
        include_suites: Vec<String>,

        /// Optional SKR1 reverse-index file (`.skr1` / `.skr1.zst`) or `.git/mq/cache` dir
        /// for zero-Bazel `< 1 ms` impact calculation (falls back cleanly on miss).
        #[arg(long = "skr1")]
        skr1: Option<PathBuf>,

        /// Optional expected SKR1 flags fingerprint (defaults to `MQ_SKR1_FLAGS_HASH` if set).
        #[arg(long = "flags-hash")]
        flags_hash: Option<String>,

        /// Output structured JSON (`changed_files`, `changed_external_repos`, `impacted_targets`, `full_rebuild`).
        #[arg(long)]
        json: bool,
    },

    /// Single-query `git-mq` batch impact plugin (`ImpactRequest` JSON v1 on stdin -> `ImpactResponse` JSON v1 on stdout).
    MqImpact {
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
    },

    /// Build a zero-Bazel `SKR1` inverted action/dependency index from Bazel `aquery` (+ optional `query` metadata).
    IndexSkr1 {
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

        /// Zstd-compress the output (`rdeps.skr1.zst`).
        #[arg(long)]
        compress: bool,
    },

    /// Print a deterministic, self-versioning CI cache key for snapshots or stat caches.
    CacheKey {
        /// Cache kind (`snapshot` or `stat`).
        #[arg(long, value_enum, default_value_t = CacheKeyKind::Snapshot)]
        kind: CacheKeyKind,

        /// Platform label or slug (e.g. `//:linux_x86_64` or `linux-x86_64`).
        #[arg(long, default_value = "default")]
        platform: String,

        /// Git commit SHA or ref to embed in the key (auto-inferred from `GITHUB_SHA` when `--gha` is set).
        #[arg(long = "ref")]
        git_ref: Option<String>,

        /// GitHub Actions mode: auto-infer `--ref` from `GITHUB_SHA`.
        #[arg(long)]
        gha: bool,
    },

    /// Inspect metadata and statistics of a snapshot (`BDLT`) or reverse index (`TGR1`/`SKR1`).
    Inspect {
        /// Snapshot or reverse-index file path (or `.git/mq/cache` directory).
        snapshot: PathBuf,

        /// Optional source file path to trace in a `TGR1` index (paired with `--explain-target`).
        #[arg(long = "explain-file")]
        explain_file: Option<String>,

        /// Optional target label to trace in a `TGR1` index (paired with `--explain-file`).
        #[arg(long = "explain-target")]
        explain_target: Option<String>,
    },
}

fn main() -> Result<()> {
    let cli = Cli::parse();

    let filter = match cli.verbose {
        0 => "warn",
        1 => "info",
        _ => "debug",
    };
    tracing_subscriber::fmt()
        .with_writer(std::io::stderr)
        .with_env_filter(filter)
        .with_target(false)
        .init();

    match cli.command {
        Commands::GenerateHashes {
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
        } => {
            let t0 = Instant::now();
            if !no_default_seeds {
                seed_filepaths.extend(discover_default_seeds(&workspace_path));
            }
            let base_sha = git_rev_parse(&workspace_path, "HEAD").unwrap_or_default();
            let workspace_clean = git_workspace_is_clean(&workspace_path);
            let snap_flags_hash = snapshot_flags_fingerprint(cquery, platforms.as_deref());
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
            };
            let graph = query_build_graph(&opts)?;
            let hashes = compute_graph_hashes(
                &graph,
                &HashConfig {
                    seed_filepaths,
                    workspace_root: Some(workspace_path),
                    bzlmod_digests: None,
                    cache_path: cache,
                },
            )?;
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
        }

        Commands::GetImpactedTargets {
            starting_hashes,
            final_hashes,
            output,
            rule_classes,
            include_tags,
            mut exclude_tags,
            include_manual,
            json,
        } => {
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
                std::fs::write(&out_path, format!("{rendered}\n"))?;
            } else if !rendered.is_empty() {
                println!("{rendered}");
            }
        }

        Commands::Rdeps {
            workspace_path,
            bazel_path,
            query,
            mut changed_files,
            git_base,
            git_head,
            exclude_tags,
            include_suites,
        } => {
            if let Some(base) = git_base {
                let raw = git_name_status(&workspace_path, &base, git_head.as_deref().unwrap_or(""))?;
                let canon = canonicalize_file_changes(&raw)?;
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
            let mut seed_nodes = Vec::new();
            for f in &changed_files {
                let norm = f.replace('\\', "/");
                let norm = norm.trim_start_matches("./");
                seed_nodes.extend(graph.source_nodes_for_path(norm));
                if let Some(pkg) = build_file_package(norm) {
                    seed_nodes.extend(graph.rules_in_package(pkg));
                }
            }
            let impacted = graph.reverse_deps(&seed_nodes);
            let mut labels: Vec<&str> = impacted
                .into_iter()
                .filter_map(|id| {
                    let node = &graph.nodes[id.0 as usize];
                    if node.kind != TargetKind::Rule {
                        return None;
                    }
                    if !exclude_tags.is_empty()
                        && node.tags.iter().any(|&t| {
                            let tag = graph.interner.resolve(t);
                            if tag == "manual" && suite_member_ids.contains(&id) {
                                return false;
                            }
                            exclude_tags.iter().any(|ex| ex == tag)
                        })
                    {
                        return None;
                    }
                    Some(graph.label_of(id))
                })
                .collect();
            labels.sort_unstable();
            for l in labels {
                println!("{l}");
            }
        }

        Commands::Diff {
            base,
            head,
            gha,
            git_mq,
            workspace_path,
            bazel_path,
            query,
            cquery,
            platforms,
            rule_classes,
            mut exclude_tags,
            base_snapshot,
            write_head_snapshot,
            target_pattern_file,
            full_if,
            include_manual,
            include_suites,
            skr1,
            flags_hash,
            json,
        } => {
            if !include_manual && !exclude_tags.iter().any(|t| t == "manual") {
                exclude_tags.push("manual".to_string());
            }
            let resolved = resolve_diff_env_defaults(
                base,
                head,
                base_snapshot,
                write_head_snapshot,
                gha,
                git_mq,
                |k| std::env::var(k).ok(),
            )?;
            let base = resolved.base;
            let head = resolved.head;
            let base_snapshot = resolved.base_snapshot;
            let write_head_snapshot = resolved.write_head_snapshot;
            let needs_head_snapshot = write_head_snapshot.is_some();

            let t0 = Instant::now();
            let default_seeds = discover_default_seeds(&workspace_path);
            let mut extra_full_globs: Vec<String> = full_if.clone();
            for seed in &default_seeds {
                extra_full_globs.push(seed.to_string_lossy().replace('\\', "/"));
            }

            // Zero-Bazel SKR1/TGR1 fast path (explicit `--skr1` or auto-discovered `.git/mq/{cache,analysis-cache}`).
            // Expands directory candidates so mismatched `flags_hash` or corrupt baselines fall through cleanly.
            let auto_skr1_candidates: Vec<PathBuf> = if let Some(p) = skr1 {
                let all = resolve_all_skr1_paths(&p);
                if all.is_empty() { vec![p] } else { all }
            } else if git_mq {
                discover_mq_skr1_candidates(&workspace_path)
            } else {
                Vec::new()
            };
            let effective_flags_hash = flags_hash
                .or_else(|| std::env::var("MQ_SKR1_FLAGS_HASH").ok().filter(|s| !s.is_empty()))
                .or_else(|| platforms.clone());
            let workspace_wide_query = matches!(query.trim(), "//..." | "//...:*");
            let needs_exact_patterns = !rule_classes.is_empty()
                || exclude_tags.iter().any(|t| t != "manual")
                || include_manual;
            if !needs_head_snapshot
                && workspace_wide_query
                && !auto_skr1_candidates.is_empty()
                && let Ok(pr_changes) = git_name_status(&workspace_path, &base, head.as_deref().unwrap_or(""))
                && let Ok(canon_pr) = canonicalize_file_changes(&pr_changes)
                && let Ok(lock_change) = git::diff_bzlmod_lockfile_strict(&workspace_path, &base, head.as_deref())
            {
                let base_sha =
                    git_rev_parse(&workspace_path, &base).unwrap_or_else(|| base.clone());
                let mut full_triggers = Vec::new();
                for ch in &canon_pr {
                    if let Some(pat) = full_if.iter().find(|pat| matches_glob(pat, ch.path.as_str())) {
                        full_triggers.push(serde_json::json!({ "file": ch.path.as_str(), "pattern": pat }));
                    }
                }
                let global_seed_triggers: Vec<String> = canon_pr
                    .iter()
                    .filter(|c| tcb::is_root_global(c.path.as_str(), &extra_full_globs))
                    .map(|c| c.path.as_str().to_string())
                    .collect();
                let pr_flags = effective_flags_hash.as_deref().unwrap_or("");
                let changed_repos_for_json: Vec<String> = match &lock_change {
                    LockChange::ChangedExact(r) => r.clone(),
                    LockChange::Unchanged | LockChange::Global => Vec::new(),
                };

                for skr1_path in &auto_skr1_candidates {
                    let Ok(rev_idx) = ReverseIndex::read_from_path(skr1_path) else {
                        continue;
                    };
                    // R2-#4 & R2-#13: Workspace-wide diff requires complete universe + target metadata.
                    if !rev_idx.has_workspace_complete() {
                        info!(
                            skr1 = %skr1_path.display(),
                            format = rev_idx.format_name(),
                            "reverse index lacks FEAT_WORKSPACE_COMPLETE; skipping"
                        );
                        continue;
                    }
                    if !rev_idx.has_target_meta() {
                        info!(
                            skr1 = %skr1_path.display(),
                            format = rev_idx.format_name(),
                            "reverse index lacks FEAT_TARGET_META; skipping"
                        );
                        continue;
                    }
                    let drift_vec = if !rev_idx.baseline_sha().is_empty()
                        && rev_idx.baseline_sha() != base_sha
                    {
                        match git_name_status(&workspace_path, rev_idx.baseline_sha(), &base_sha)
                            .and_then(|dc| canonicalize_file_changes(&dc))
                        {
                            Ok(dc) => Some(dc),
                            Err(err) => {
                                info!(
                                    skr1 = %skr1_path.display(),
                                    error = %err,
                                    "failed to compute reverse-index drift; refusing stale candidate"
                                );
                                None
                            }
                        }
                    } else {
                        Some(Vec::new())
                    };
                    let drift_input = match &drift_vec {
                        Some(v) => DriftInput::Available(v),
                        None => DriftInput::Unavailable,
                    };
                    let outcome = if !full_triggers.is_empty() && !needs_exact_patterns {
                        Skr1RawOutcome::Resolved {
                            raw_target_ids: Default::default(),
                            wildcards: Default::default(),
                            full_rebuild: true,
                            widened_actions: 0,
                        }
                    } else if !full_triggers.is_empty() {
                        Skr1RawOutcome::Fallback(
                            "full-if trigger with exact filtering or --include-manual requires Bazel"
                                .into(),
                        )
                    } else {
                        match &rev_idx {
                            ReverseIndex::Tgr1(tgr1_idx) => {
                                let req = Tgr1EvalRequest {
                                    base_sha: &base_sha,
                                    pr_flags_hash: pr_flags,
                                    require_flags_match: effective_flags_hash.is_some(),
                                    allow_stale_drift_widening: true,
                                    drift: drift_input,
                                    pr_changes: &canon_pr,
                                    lock: &lock_change,
                                    extra_full_globs: &extra_full_globs,
                                    include_suites: &include_suites,
                                    needs_exact_patterns,
                                    base_sha_mq_mode: false,
                                };
                                tgr1_idx.eval_raw(&req)
                            }
                            ReverseIndex::Skr1(skr1_idx) => {
                                let req = Skr1EvalRequest {
                                    baseline_sha: &skr1_idx.baseline_sha,
                                    base_sha: &base_sha,
                                    index_flags_hash: &skr1_idx.flags_hash,
                                    pr_flags_hash: pr_flags,
                                    require_flags_match: effective_flags_hash.is_some(),
                                    allow_stale_drift_widening: true,
                                    drift: drift_input,
                                    pr_changes: &canon_pr,
                                    lock: &lock_change,
                                    extra_full_globs: &extra_full_globs,
                                    include_suites: &include_suites,
                                    needs_exact_patterns,
                                };
                                eval_skr1_raw(skr1_idx, &req)
                            }
                        }
                    };
                    if let Skr1RawOutcome::Resolved {
                        raw_target_ids,
                        wildcards,
                        full_rebuild: is_full,
                        ..
                    } = outcome
                    {
                        let suite_members: rustc_hash::FxHashSet<u32> = match &rev_idx {
                            ReverseIndex::Tgr1(t) => t.expand_suites(&include_suites).into_iter().collect(),
                            ReverseIndex::Skr1(s) => s.suite_member_tids(&include_suites),
                        };
                        let allow_manual = |lbl: &str| match &rev_idx {
                            ReverseIndex::Tgr1(t) => t
                                .label_to_target
                                .get(lbl)
                                .is_some_and(|tid| suite_members.contains(tid)),
                            ReverseIndex::Skr1(s) => s
                                .label_to_target
                                .get(lbl)
                                .is_some_and(|tid| suite_members.contains(tid)),
                        };
                        let tcb_filter = TargetFilter {
                            rule_classes: &rule_classes,
                            include_tags: &[],
                            exclude_tags: &exclude_tags,
                            allow_manual_label: &allow_manual,
                            drop_test_suites: !include_suites.is_empty(),
                        };
                        let mut target_tags_map = serde_json::Map::new();
                        let impacted_targets: Vec<String> = if is_full {
                            full_rebuild_patterns(&include_suites)
                        } else {
                            let mut out = std::collections::BTreeSet::new();
                            for w in wildcards {
                                out.insert(w);
                            }
                            for tid in raw_target_ids {
                                let (label, rc, is_manual, tags): (&str, &str, bool, &[String]) =
                                    match &rev_idx {
                                        ReverseIndex::Tgr1(idx) => {
                                            let t = &idx.targets[tid as usize];
                                            (
                                                &t.label,
                                                &t.rule_class,
                                                (t.flags & TGR1_TARGET_IS_MANUAL) != 0,
                                                &t.tags,
                                            )
                                        }
                                        ReverseIndex::Skr1(idx) => {
                                            let t = &idx.targets[tid as usize];
                                            (
                                                &t.label,
                                                &t.rule_class,
                                                (t.flags & bazel_delta::skr1::TARGET_IS_MANUAL) != 0,
                                                &t.tags,
                                            )
                                        }
                                    };
                                if !label.starts_with("//") {
                                    continue;
                                }
                                if !include_manual && is_manual && !suite_members.contains(&tid) {
                                    continue;
                                }
                                if !target_matches_filter(label, rc, tags, &tcb_filter) {
                                    continue;
                                }
                                let clean_tags: Vec<String> = tags
                                    .iter()
                                    .filter(|tag| !tag.starts_with("skr1:suite="))
                                    .cloned()
                                    .collect();
                                if !clean_tags.is_empty() {
                                    target_tags_map.insert(
                                        label.to_owned(),
                                        serde_json::json!(clean_tags),
                                    );
                                }
                                out.insert(label.to_owned());
                            }
                            out.into_iter().collect()
                        };
                        if let Some(ref pattern_path) = target_pattern_file {
                            write_target_pattern_file(pattern_path, &impacted_targets)?;
                        }
                        info!(
                            targets = impacted_targets.len(),
                            elapsed_us = t0.elapsed().as_micros(),
                            format = rev_idx.format_name(),
                            skr1 = %skr1_path.display(),
                            "resolved diff via reverse-index fast path (0 Bazel calls)"
                        );
                        if json {
                            let changed_files: Vec<String> =
                                pr_changes.iter().map(|c| c.path.clone()).collect();
                            println!(
                                "{}",
                                serde_json::to_string_pretty(&serde_json::json!({
                                    "changed_files": changed_files,
                                    "changed_external_repos": changed_repos_for_json,
                                    "impacted_targets": impacted_targets,
                                    "target_tags": target_tags_map,
                                    "global_seed_triggers": global_seed_triggers,
                                    "full_rebuild": is_full || !full_triggers.is_empty(),
                                    "full_rebuild_triggers": full_triggers,
                                    "base_snapshot_hit": false,
                                    "skr1_fast_path": true,
                                }))?
                            );
                        } else {
                            for t in impacted_targets {
                                println!("{t}");
                            }
                        }
                        return Ok(());
                    } else if let Skr1RawOutcome::Fallback(reason) = outcome {
                        info!(skr1 = %skr1_path.display(), reason = %reason, "SKR1 candidate fell back");
                    }
                }
            }
            // Load optional base snapshot concurrently while git + Bazel run.
            let base_snap_handle = base_snapshot.map(|src| {
                std::thread::spawn(move || load_snapshot_from_path_or_url(&src))
            });

            // R2-#10: Strict Git adapter (never fall back to lossy `git::changed_files` on parse failure).
            let raw_git_changes =
                git_name_status(&workspace_path, &base, head.as_deref().unwrap_or(""))
                    .context("failed to read strict git diff --name-status -z")?;
            let canon_changes = canonicalize_file_changes(&raw_git_changes)
                .context("failed to canonicalize git diff paths")?;
            let changed_files: Vec<String> = canon_changes
                .iter()
                .map(|c| c.path.as_str().to_string())
                .collect();
            let lock_change =
                git::diff_bzlmod_lockfile_strict(&workspace_path, &base, head.as_deref())?;
            let (changed_repos, lock_global_changed) = match lock_change {
                LockChange::Unchanged => (Vec::new(), false),
                LockChange::ChangedExact(repos) => (repos, false),
                LockChange::Global => (Vec::new(), true),
            };

            let mut full_rebuild_triggers: Vec<serde_json::Value> = changed_files
                .iter()
                .filter_map(|f| {
                    full_if
                        .iter()
                        .find(|pat| matches_glob(pat, f))
                        .map(|pat| serde_json::json!({ "file": f, "pattern": pat }))
                })
                .collect();
            if lock_global_changed {
                full_rebuild_triggers.push(serde_json::json!({
                    "file": "MODULE.bazel.lock",
                    "pattern": "bzlmod_global_or_unparseable"
                }));
            }
            let global_seed_triggers: Vec<String> = changed_files
                .iter()
                .filter(|f| tcb::is_root_global(f, &extra_full_globs))
                .cloned()
                .collect();

            let base_sha =
                git_rev_parse(&workspace_path, &base).unwrap_or_else(|| base.clone());
            let checked_out_head = git_rev_parse(&workspace_path, "HEAD").unwrap_or_default();
            let head_matches_checkout = !checked_out_head.is_empty()
                && head.as_deref().is_none_or(|h| {
                    git_rev_parse(&workspace_path, h).as_deref() == Some(checked_out_head.as_str())
                });
            // R4-#12: When live Bazel queries a checkout that differs from explicit `--head` and
            // changes exist, fail closed to full rebuild so targets added in `--head` aren't missed.
            if head.is_some() && !head_matches_checkout && !canon_changes.is_empty() {
                full_rebuild_triggers.push(serde_json::json!({
                    "file": head.as_deref().unwrap_or(""),
                    "pattern": "checkout_head_mismatch"
                }));
            }
            let full_rebuild = !full_rebuild_triggers.is_empty();
            let head_sha = if head_matches_checkout {
                checked_out_head
            } else {
                String::new()
            };
            let workspace_clean = head_matches_checkout && git_workspace_is_clean(&workspace_path);
            let snap_flags_hash = snapshot_flags_fingerprint(cquery, platforms.as_deref());
            let query_for_prov = query.clone();

            let mut target_tags: std::collections::BTreeMap<String, Vec<String>> =
                std::collections::BTreeMap::new();
            let (impacted_targets, base_snapshot_hit): (Vec<String>, bool) = if full_rebuild && !needs_exact_patterns {
                // If `--write-head-snapshot` was requested, still run the single Bazel query
                // so merge-queue snapshot chaining stays unbroken across full-rebuild commits.
                if let Some(ref snap_path) = write_head_snapshot {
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
                        ..Default::default()
                    };
                    let graph = query_build_graph(&opts)?;
                    let hashes = compute_graph_hashes(
                        &graph,
                        &HashConfig {
                            seed_filepaths: default_seeds.clone(),
                            workspace_root: Some(opts.workspace_path.clone()),
                            bzlmod_digests: None,
                            cache_path: None,
                        },
                    )?;
                    let mut head_snap = Snapshot::from_graph(&graph, &hashes, true);
                    head_snap.provenance = Some(SnapshotProvenance {
                        base_sha: head_sha.clone(),
                        query_expr: query_for_prov.clone(),
                        flags_hash: snap_flags_hash.clone(),
                        workspace_clean,
                        partial_keep_going: graph.partial_keep_going,
                    });
                    head_snap
                        .write_to_path_atomic(snap_path, SnapshotFormat::Binary)
                        .with_context(|| {
                            format!("failed to write head snapshot to {}", snap_path.display())
                        })?;
                }
                let base_snapshot_hit = base_snap_handle
                    .and_then(|h| h.join().ok().flatten())
                    .is_some();
                (full_rebuild_patterns(&include_suites), base_snapshot_hit)
            } else {
                let global_seed_changed = !global_seed_triggers.is_empty() || full_rebuild;

                // When external repos changed in `MODULE.bazel.lock` and the user kept the default
                // main-repo query (`//...:*`), push the exact changed repos into Bazel's `rdeps`
                // filter so Bazel traces direct + transitive external edges in Skyframe without
                // serializing untouched external repositories.
                let effective_query = if !changed_repos.is_empty() && query == "//...:*" {
                    let base_universe = if cquery { "//..." } else { "//...:*" };
                    build_external_pushdown_query(&changed_repos, base_universe)
                } else {
                    query
                };

                let opts = BazelQueryOptions {
                    bazel_bin: bazel_path,
                    workspace_path,
                    query_expression: effective_query,
                    mode: if cquery {
                        QueryMode::Cquery
                    } else {
                        QueryMode::Query
                    },
                    platforms,
                    ..Default::default()
                };
                let graph = query_build_graph(&opts)?;
                let raw_base_snap = base_snap_handle.and_then(|h| h.join().ok().flatten());
                // P0.2: Reject a snapshot whose authenticated provenance explicitly belongs to a
                // different revision/query/config; only suppress conservative deletion seeding when
                // provenance is authenticated and matches `(base_sha, query, flags)`.
                let base_snap = raw_base_snap.filter(|s| {
                    match &s.provenance {
                        Some(p) => {
                            !p.partial_keep_going
                                && p.workspace_clean
                                && (p.base_sha.is_empty() || p.base_sha == base_sha)
                                && (p.query_expr.is_empty() || p.query_expr == query_for_prov)
                                && (p.flags_hash.is_empty() || p.flags_hash == snap_flags_hash)
                        }
                        None => true,
                    }
                });
                let base_snapshot_hit = base_snap.is_some();
                let trusted_base_snapshot = base_snap
                    .as_ref()
                    .is_some_and(|s| s.provenance_matches(&base_sha, &query_for_prov, &snap_flags_hash));

                // Expand explicit `--include-suite` labels (e.g. `//rbe:verify_matrix`) so
                // their affected `manual` member targets pass through while unrelated `manual`
                // targets remain excluded.
                let suite_member_ids = graph.expand_suites(&include_suites);
                let suite_member_labels: rustc_hash::FxHashSet<String> = suite_member_ids
                    .iter()
                    .map(|&id| graph.label_of(id).to_owned())
                    .collect();

                let impacted_ids: Vec<NodeId> = if global_seed_changed {
                    (0..graph.nodes.len()).map(|i| NodeId(i as u32)).collect()
                } else {
                    let mut seeds = Vec::new();
                    let mut force_all_nodes = false;
                    let mut known_pkgs: rustc_hash::FxHashSet<String> = Default::default();
                    if !trusted_base_snapshot {
                        for node in &graph.nodes {
                            if node.kind == TargetKind::Rule
                                && let Some(parsed) = parse_label(graph.interner.resolve(node.label))
                                && parsed.is_main_repo()
                            {
                                known_pkgs.insert(parsed.package.to_owned());
                            }
                        }
                    }

                    for ch in &canon_changes {
                        let f = ch.path.as_str();
                        let kind = ch.kind;
                        let matched_nodes = graph.source_nodes_for_path(f);
                        let in_graph = !matched_nodes.is_empty();
                        seeds.extend(matched_nodes);
                        if !trusted_base_snapshot {
                            if let Some(pkg) = build_file_package(f) {
                                seeds.extend(graph.rules_in_package(pkg));
                                // R2-#1: Adding/deleting/type-changing a BUILD file alters package
                                // boundaries for parent recursive `glob(...)` even when the new
                                // BUILD file is itself indexed as a source node in the head graph.
                                if kind != ChangeKind::Modified {
                                    let mut cur = std::path::Path::new(pkg).parent();
                                    while let Some(d) = cur {
                                        let ps = d.to_string_lossy().replace('\\', "/");
                                        if known_pkgs.contains(&ps) {
                                            seeds.extend(graph.rules_in_package(&ps));
                                            break;
                                        }
                                        cur = d.parent();
                                    }
                                }
                            } else if tcb::is_bzl_file(f) && !in_graph && kind != ChangeKind::Added {
                                // Unindexed .bzl edit (e.g. MODULE.bazel extension) -> fail closed!
                                force_all_nodes = true;
                            }
                            // A01: Deleted/Added/TypeChanged path missing from head graph
                            // (e.g., deleted globbed source!) -> conservatively seed containing
                            // or nearest existing ancestor package rules!
                            if !in_graph && kind != ChangeKind::Modified {
                                let mut cur = std::path::Path::new(f).parent();
                                while let Some(d) = cur {
                                    let ps = d.to_string_lossy().replace('\\', "/");
                                    if known_pkgs.contains(&ps) {
                                        seeds.extend(graph.rules_in_package(&ps));
                                        break;
                                    }
                                    cur = d.parent();
                                }
                            }
                        }
                    }
                    if !changed_repos.is_empty() {
                        let mut matched_repos: rustc_hash::FxHashSet<usize> = Default::default();
                        for (i, node) in graph.nodes.iter().enumerate() {
                            let lbl = graph.interner.resolve(node.label);
                            if let Some(parsed) = parse_label(lbl)
                                && !parsed.is_main_repo()
                            {
                                let mut hit = false;
                                for (ri, r) in changed_repos.iter().enumerate() {
                                    if tcb::ext_repo_matches(parsed.repo, r) {
                                        matched_repos.insert(ri);
                                        hit = true;
                                    }
                                }
                                if hit {
                                    seeds.push(NodeId(i as u32));
                                }
                            }
                        }
                        // P0.9: If any changed external repo matched 0 targets in the graph
                        // (e.g. Starlark-only / toolchain / loading-only repo), fail closed!
                        if matched_repos.len() < changed_repos.len() {
                            force_all_nodes = true;
                        }
                    }
                    if force_all_nodes {
                        (0..graph.nodes.len()).map(|i| NodeId(i as u32)).collect()
                    } else {
                        graph.reverse_deps(&seeds)
                    }
                };

                let allow_manual = |lbl: &str| suite_member_labels.contains(lbl);
                let tcb_filter = TargetFilter {
                    rule_classes: &rule_classes,
                    include_tags: &[],
                    exclude_tags: &exclude_tags,
                    allow_manual_label: &allow_manual,
                    drop_test_suites: !include_suites.is_empty(),
                };

                let mut targets: Vec<String> = impacted_ids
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
                        if !target_matches_filter(label, rc, &tags, &tcb_filter) {
                            return None;
                        }
                        if json && !tags.is_empty() {
                            target_tags.insert(label.to_owned(), tags);
                        }
                        Some(label.to_owned())
                    })
                    .collect();

                if base_snap.is_some() || write_head_snapshot.is_some() {
                    let hashes = compute_graph_hashes(
                        &graph,
                        &HashConfig {
                            seed_filepaths: default_seeds.clone(),
                            workspace_root: Some(opts.workspace_path.clone()),
                            bzlmod_digests: None,
                            cache_path: None,
                        },
                    )?;
                    let mut head_snap = Snapshot::from_graph(&graph, &hashes, true);
                    head_snap.provenance = Some(SnapshotProvenance {
                        base_sha: head_sha.clone(),
                        query_expr: query_for_prov.clone(),
                        flags_hash: snap_flags_hash.clone(),
                        workspace_clean,
                        partial_keep_going: graph.partial_keep_going,
                    });

                    if let Some(ref base_snap) = base_snap {
                        let filter = if base_snap.has_metadata {
                            DiffFilter {
                                target_kinds: vec![TargetKind::Rule],
                                rule_classes: rule_classes.clone(),
                                include_tags: Vec::new(),
                                exclude_tags: exclude_tags.clone(),
                                allow_manual_labels: suite_member_labels.clone(),
                            }
                        } else {
                            // Metadata-less JSON base snapshot: diff raw label hashes here and
                            // enforce exact `tcb_filter` against the live head `BuildGraph` below.
                            DiffFilter::default()
                        };
                        let snap_diff = try_diff_snapshots(base_snap, &head_snap, &filter)
                            .context("snapshot merge-diff failed validation")?;
                        for lbl in snap_diff.impacted() {
                            if !base_snap.has_metadata {
                                let Some(id) = graph.node_by_label(lbl) else {
                                    continue;
                                };
                                let node = &graph.nodes[id.0 as usize];
                                if node.kind != TargetKind::Rule {
                                    continue;
                                }
                                let rc = node
                                    .rule_class
                                    .map(|s| graph.interner.resolve(s))
                                    .unwrap_or("");
                                let tags: Vec<String> = node
                                    .tags
                                    .iter()
                                    .map(|&t| graph.interner.resolve(t).to_owned())
                                    .collect();
                                if !target_matches_filter(lbl, rc, &tags, &tcb_filter) {
                                    continue;
                                }
                            }
                            if !include_suites.is_empty()
                                && rule_classes.is_empty()
                                && graph
                                    .node_by_label(lbl)
                                    .and_then(|id| graph.rule_class_of(id))
                                    == Some("test_suite")
                            {
                                continue;
                            }
                            if json && !target_tags.contains_key(lbl) {
                                if let Some(id) = graph.node_by_label(lbl) {
                                    let tags: Vec<String> = graph.nodes[id.0 as usize]
                                        .tags
                                        .iter()
                                        .map(|&t| graph.interner.resolve(t).to_owned())
                                        .collect();
                                    if !tags.is_empty() {
                                        target_tags.insert(lbl.to_owned(), tags);
                                    }
                                }
                            }
                            targets.push(lbl.to_owned());
                        }
                    }

                    if let Some(ref snap_path) = write_head_snapshot {
                        head_snap
                            .write_to_path_atomic(snap_path, SnapshotFormat::Binary)
                            .with_context(|| {
                                format!(
                                    "failed to write head snapshot to {}",
                                    snap_path.display()
                                )
                            })?;
                    }
                }

                targets.sort_unstable();
                targets.dedup();
                (targets, base_snapshot_hit)
            };

            if let Some(ref pattern_file) = target_pattern_file {
                write_target_pattern_file(pattern_file, &impacted_targets).with_context(|| {
                    format!(
                        "failed to write target pattern file to {}",
                        pattern_file.display()
                    )
                })?;
            }

            info!(
                changed_files = changed_files.len(),
                changed_repos = changed_repos.len(),
                impacted = impacted_targets.len(),
                full_rebuild,
                full_rebuild_triggers = full_rebuild_triggers.len(),
                global_seed_triggers = global_seed_triggers.len(),
                base_snapshot_hit,
                elapsed_ms = t0.elapsed().as_millis(),
                "computed git-aware diff"
            );

            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "changed_files": changed_files,
                        "changed_external_repos": changed_repos,
                        "impacted_targets": impacted_targets,
                        "target_tags": target_tags,
                        "full_rebuild": full_rebuild,
                        "full_rebuild_triggers": full_rebuild_triggers,
                        "global_seed_triggers": global_seed_triggers,
                        "base_snapshot_hit": base_snapshot_hit,
                    }))?
                );
            } else {
                for t in impacted_targets {
                    println!("{t}");
                }
            }
        }

        Commands::MqImpact {
            workspace_path,
            bazel_path,
            query,
            universe,
            always_verify,
            exclude_affected,
            barrier_paths,
            skr1,
            flags_hash,
        } => {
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
                discover_mq_skr1_candidates(&workspace_path)
            };
            let effective_flags_hash = flags_hash
                .or_else(|| std::env::var("MQ_SKR1_FLAGS_HASH").ok().filter(|s| !s.is_empty()));
            let mut skr1_resp = None;
            for p in &skr1_candidates {
                let Ok(idx) = ReverseIndex::read_from_path(p) else {
                    continue;
                };
                match idx.evaluate_mq_batch(
                    &workspace_path,
                    &req.base_sha,
                    &cfg,
                    &req.changes,
                    effective_flags_hash.as_deref(),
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
            let resp = match skr1_resp {
                Some(r) => r,
                None => {
                    let r = run_mq_impact(&bazel_path, &workspace_path, &cfg, &req)?;
                    info!(
                        items = r.results.len(),
                        elapsed_ms = t0.elapsed().as_millis(),
                        "computed git-mq batch impact via Bazel query"
                    );
                    r
                }
            };
            println!("{}", serde_json::to_string(&resp)?);
        }

        Commands::IndexSkr1 {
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
            compress,
        } => {
            let t0 = Instant::now();
            let baseline_sha = if git_workspace_is_clean(&workspace_path) {
                git_rev_parse(&workspace_path, "HEAD").unwrap_or_else(|| "HEAD".to_string())
            } else {
                tracing::warn!(
                    workspace = %workspace_path.display(),
                    "workspace has uncommitted edits during index-skr1; refusing clean HEAD SHA attribution"
                );
                String::new()
            };
            // R4-#5: When config-affecting `--bazel-arg` flags customize the build configuration
            // and `--flags-hash` was left at `"default"`, derive a deterministic fingerprint from
            // the ordered flags so config-specific indexes are never silently reused under default.
            let config_bazel_args: Vec<&String> = bazel_args
                .iter()
                .filter(|f| {
                    !f.starts_with("--lockfile_mode")
                        && !f.starts_with("--noshow_progress")
                        && !f.starts_with("--show_progress")
                        && !f.starts_with("--curses")
                        && !f.starts_with("--color")
                })
                .collect();
            let effective_flags_hash = if flags_hash == "default" && !config_bazel_args.is_empty() {
                // Preserve exact flag order because later Bazel flags override earlier ones.
                let mut h = blake3::Hasher::new();
                h.update(b"BAZEL_ARGS\0");
                for a in &config_bazel_args {
                    h.update(&(a.len() as u64).to_le_bytes());
                    h.update(a.as_bytes());
                }
                let hex = bazel_delta::hasher::hex_encode(h.finalize().as_bytes());
                format!("args:{}", &hex[..16])
            } else {
                flags_hash
            };
            // R4-#6: Include transitive external action intermediaries (`deps(query)`) so
            // `main -> external -> main` action chains are preserved and contracted cleanly by TGR1.
            let aquery_expr = if query.contains("deps(") || query.contains("filter(") {
                query.clone()
            } else {
                format!("deps({query})")
            };
            // When `--with-declared-overlay` is NOT separating pruned vs declared inputs, pass
            // `--include_pruned_inputs` on the single `aquery` pass so `FEAT_DECLARED_OVERLAY`
            // is guaranteed at zero extra Bazel cost (unblocking stale-drift widening).
            let mut aquery_idx = query_action_index(
                &bazel_path,
                &workspace_path,
                &aquery_expr,
                !with_declared_overlay,
                &bazel_args,
                &baseline_sha,
                &effective_flags_hash,
            )?;
            if with_declared_overlay {
                let declared = query_action_index(
                    &bazel_path,
                    &workspace_path,
                    &aquery_expr,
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
                let query_flags: Vec<String> = bazel_args
                    .iter()
                    .filter(|f| {
                        f.starts_with("--lockfile_mode")
                            || f.starts_with("--repo_env")
                            || f.starts_with("--override_module")
                            || f.starts_with("--enable_bzlmod")
                            || f.starts_with("--noenable_bzlmod")
                            || f.starts_with("--incompatible_")
                            || f.starts_with("--noincompatible_")
                    })
                    .cloned()
                    .collect();
                let qopts = BazelQueryOptions {
                    bazel_bin: bazel_path.clone(),
                    workspace_path: workspace_path.clone(),
                    query_expression: q_expr,
                    mode: QueryMode::Query,
                    command_flags: query_flags,
                    ..Default::default()
                };
                Some(query_build_graph(&qopts)?)
            };
            let mut skr1 = Skr1Index::from_action_index(&aquery_idx, query_graph.as_ref());
            if is_workspace_complete_query(&query) {
                skr1.feature_flags |= FEAT_WORKSPACE_COMPLETE;
            }
            match format {
                IndexFormatArg::Tgr1 => {
                    let tgr1 = Tgr1Index::from_skr1(&skr1);
                    if let Some(ref out_path) = output {
                        write_tgr1_atomic(&tgr1, out_path, compress)?;
                        println!("{}", out_path.display());
                    }
                    if let Some(ref dir) = cache_dir {
                        let published = publish_baseline_tgr1(dir, &branch, &tgr1, compress)?;
                        println!("{}", published.display());
                    }
                    if output.is_none() && cache_dir.is_none() {
                        let default_cache = discover_mq_cache_dir(&workspace_path)
                            .unwrap_or_else(|| workspace_path.join(".git/mq/cache"));
                        let published =
                            publish_baseline_tgr1(&default_cache, &branch, &tgr1, compress)?;
                        println!("{}", published.display());
                    }
                    info!(
                        targets = tgr1.targets.len(),
                        rdeps_edges = tgr1.target_rdeps.edges.len(),
                        files = tgr1.file_paths.len(),
                        ext_repos = tgr1.ext_repo_names.len(),
                        elapsed_ms = t0.elapsed().as_millis(),
                        "indexed TGR1 collapsed target baseline"
                    );
                }
                IndexFormatArg::Skr1 => {
                    if let Some(ref out_path) = output {
                        skr1.write_atomic(out_path, compress)?;
                        println!("{}", out_path.display());
                    }
                    if let Some(ref dir) = cache_dir {
                        let published = publish_baseline_skr1(dir, &branch, &skr1, compress)?;
                        println!("{}", published.display());
                    }
                    if output.is_none() && cache_dir.is_none() {
                        let default_cache = discover_mq_cache_dir(&workspace_path)
                            .unwrap_or_else(|| workspace_path.join(".git/mq/cache"));
                        let published =
                            publish_baseline_skr1(&default_cache, &branch, &skr1, compress)?;
                        println!("{}", published.display());
                    }
                    info!(
                        targets = skr1.targets.len(),
                        actions = skr1.actions.len(),
                        artifacts = skr1.artifacts.len(),
                        ext_repos = skr1.ext_repo_names.len(),
                        elapsed_ms = t0.elapsed().as_millis(),
                        "indexed SKR1 baseline"
                    );
                }
            }
        }

        Commands::CacheKey {
            kind,
            platform,
            git_ref,
            gha,
        } => {
            let ver = env!("CARGO_PKG_VERSION");
            let resolved_ref = match git_ref {
                Some(r) => r,
                None if gha => std::env::var("GITHUB_SHA")
                    .context("--gha requires --ref or GITHUB_SHA")?,
                None => "head".to_string(),
            };
            let slug: String = platform
                .trim_start_matches("//")
                .trim_start_matches(':')
                .chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                        c
                    } else {
                        '-'
                    }
                })
                .collect();
            let (prefix, schema) = match kind {
                CacheKeyKind::Snapshot => ("snap", "bdlt4"),
                CacheKeyKind::Stat => ("stat", "bdlc3"),
            };
            println!("bazel-delta-{prefix}-{ver}-{schema}-{slug}-{resolved_ref}");
        }

        Commands::Inspect {
            snapshot,
            explain_file,
            explain_target,
        } => {
            if let Ok(rev) = ReverseIndex::read_from_path(&snapshot) {
                match rev {
                    ReverseIndex::Tgr1(t) => {
                        println!("Reverse Index: {} (TGR1 v1)", snapshot.display());
                        println!("Baseline SHA:  {}", t.baseline_sha);
                        println!("Flags hash:    {}", t.flags_hash);
                        println!("Features:      0x{:02x}", t.feature_flags);
                        println!("Packages:      {}", t.packages.len());
                        println!("Targets:       {}", t.targets.len());
                        println!("Target edges:  {}", t.target_rdeps.edges.len());
                        println!("Pruned edges:  {}", t.pruned_rdeps.edges.len());
                        println!("Files:         {}", t.file_paths.len());
                        println!("FileDeps:      {}", t.file_dep_paths.len());
                        println!("DirDeps:       {}", t.dir_paths.len());
                        println!("ExtRepos:      {}", t.ext_repo_names.len());
                        if let (Some(f), Some(tgt)) = (explain_file.as_deref(), explain_target.as_deref()) {
                            match t.explain_path(f, tgt) {
                                Some(chain) => println!("Explain:       {}", chain.join(" -> ")),
                                None => println!("Explain:       no collapsed path from `{f}` to `{tgt}`"),
                            }
                        }
                    }
                    ReverseIndex::Skr1(s) => {
                        println!("Reverse Index: {} (SKR1 v2)", snapshot.display());
                        println!("Baseline SHA:  {}", s.baseline_sha);
                        println!("Flags hash:    {}", s.flags_hash);
                        println!("Features:      0x{:02x}", s.feature_flags);
                        println!("Targets:       {}", s.targets.len());
                        println!("Actions:       {}", s.actions.len());
                        println!("Artifacts:     {}", s.artifacts.len());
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
        }
    }

    Ok(())
}

/// Returns true iff `q` is provably an additive union (`+`) of positive target patterns
/// that includes the full main-repo universe (`//...`, `//...:*`, or `//...:all`).
fn is_workspace_complete_query(q: &str) -> bool {
    let q = q.trim();
    if q.is_empty() {
        return false;
    }
    let mut has_all = false;
    for raw_term in q.split('+') {
        let term = raw_term.trim();
        if term.is_empty()
            || term.chars().any(char::is_whitespace)
            || term.starts_with('-')
            || term.contains("-//")
            || term.contains("-@")
            || term.contains('^')
            || term.contains('(')
            || term.contains(')')
            || term.contains('\'')
            || term.contains('"')
            || (!term.starts_with("//") && !term.starts_with('@'))
        {
            return false;
        }
        if matches!(term, "//..." | "//...:*" | "//...:all") {
            has_all = true;
        }
    }
    has_all
}

/// Uploads a generated snapshot file to an HTTP(S) URL via `curl -fsSL -T`.
/// Honors optional `BAZEL_DELTA_UPLOAD_HEADER` (e.g. `Authorization: Bearer ...`).
/// Resolves a Git ref to its full 40-hex commit SHA.
fn git_rev_parse(workspace: &std::path::Path, rev: &str) -> Option<String> {
    let out = std::process::Command::new("git")
        .current_dir(workspace)
        .args(["rev-parse", "--verify", rev])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    (!s.is_empty()).then_some(s)
}

/// Returns true iff `workspace` is a clean Git working tree (ignoring Bazel's own root
/// convenience symlinks like `bazel-bin`/`bazel-out`/`bazel-testlogs`/`bazel-<ws>`).
/// Returns false on non-Git dirs or Git errors (fail closed for provenance attribution).
fn git_workspace_is_clean(workspace: &std::path::Path) -> bool {
    let Ok(out) = std::process::Command::new("git")
        .current_dir(workspace)
        .args(["status", "--porcelain"])
        .output()
    else {
        return false;
    };
    if !out.status.success() {
        return false;
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    stdout.lines().all(|line| {
        if let Some(rel) = line.strip_prefix("?? ") {
            let trimmed = rel.trim();
            if !trimmed.contains('/') && trimmed.starts_with("bazel-") {
                let p = workspace.join(trimmed);
                if p.symlink_metadata().is_ok_and(|m| m.file_type().is_symlink()) {
                    return true;
                }
            }
        }
        false
    })
}

fn snapshot_flags_fingerprint(cquery: bool, platforms: Option<&str>) -> String {
    match (cquery, platforms) {
        (true, Some(p)) => format!("cquery:{p}"),
        (true, None) => "cquery:default".to_string(),
        (false, _) => "query:default".to_string(),
    }
}

/// Discovers `<git-common-dir>/mq/cache` for worktrees and primary checkouts alike.
fn discover_mq_cache_dir(workspace: &std::path::Path) -> Option<PathBuf> {
    let out = std::process::Command::new("git")
        .current_dir(workspace)
        .args(["rev-parse", "--git-common-dir"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let raw = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if raw.is_empty() {
        return None;
    }
    let common = {
        let p = PathBuf::from(&raw);
        if p.is_absolute() { p } else { workspace.join(p) }
    };
    let cache = common.join("mq").join("cache");
    cache.exists().then_some(cache)
}

/// Discovers all candidate `rdeps.skr1{,.zst}` baselines in priority order:
///   1. Explicit `MQ_SKR1_PATH` env var
///   2. `<git-common-dir>/mq/cache` (dedicated full-matrix SKR1 baselines)
///   3. `<git-common-dir>/mq/analysis-cache/base/*` (in-JVM SKY5 SKR1 baselines, newest first)
/// Returning all candidates lets callers skip a partial/stale index and fall through cleanly.
/// Disabled when `BAZEL_DELTA_NO_SKR1=1`.
fn discover_mq_skr1_candidates(workspace: &std::path::Path) -> Vec<PathBuf> {
    if std::env::var("BAZEL_DELTA_NO_SKR1").ok().as_deref() == Some("1") {
        return Vec::new();
    }
    let mut out = Vec::new();
    if let Ok(explicit) = std::env::var("MQ_SKR1_PATH") {
        let trimmed = explicit.trim();
        if !trimmed.is_empty() {
            for p in resolve_all_skr1_paths(std::path::Path::new(trimmed)) {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
        }
    }
    let Some(common_out) = std::process::Command::new("git")
        .current_dir(workspace)
        .args(["rev-parse", "--git-common-dir"])
        .output()
        .ok()
    else {
        return out;
    };
    if !common_out.status.success() {
        return out;
    }
    let raw = String::from_utf8_lossy(&common_out.stdout).trim().to_string();
    if raw.is_empty() {
        return out;
    }
    let common = {
        let p = PathBuf::from(&raw);
        if p.is_absolute() { p } else { workspace.join(p) }
    };
    for resolved in resolve_all_skr1_paths(&common.join("mq").join("cache")) {
        if !out.contains(&resolved) {
            out.push(resolved);
        }
    }
    let ac_base = common.join("mq").join("analysis-cache").join("base");
    let mut ac_found: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    if let Ok(entries) = std::fs::read_dir(&ac_base) {
        for e in entries.flatten() {
            if e.path().is_dir()
                && let Ok(resolved) = bazel_delta::skr1::resolve_skr1_path(&e.path())
            {
                let mtime = std::fs::metadata(&resolved)
                    .and_then(|m| m.modified())
                    .unwrap_or(std::time::UNIX_EPOCH);
                ac_found.push((mtime, resolved));
            }
        }
    }
    ac_found.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, p) in ac_found {
        if !out.contains(&p) {
            out.push(p);
        }
    }
    out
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

/// Loads a `Snapshot` from a local file path or an HTTP(S) URL (via `curl -fsSL`).
/// Returns `None` on cache miss / 404 so callers fall back cleanly to git-aware `rdeps`.
fn load_snapshot_from_path_or_url(src: &str) -> Option<Snapshot> {
    if src.starts_with("http://") || src.starts_with("https://") {
        use std::sync::atomic::{AtomicU64, Ordering};
        static DL_SEQ: AtomicU64 = AtomicU64::new(0);
        let seq = DL_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = std::env::temp_dir().join(format!(
            "bazel-delta-base-{}-{seq}.bdlt",
            std::process::id()
        ));
        let status = std::process::Command::new("curl")
            .args(["-fsSL", "-o"])
            .arg(&tmp)
            .arg(src)
            .status()
            .ok()?;
        if !status.success() {
            let _ = std::fs::remove_file(&tmp);
            return None;
        }
        let snap = Snapshot::read_from_path(&tmp).ok();
        let _ = std::fs::remove_file(&tmp);
        snap
    } else {
        Snapshot::read_from_path(std::path::Path::new(src)).ok()
    }
}

/// Atomically writes one target label per line to `path` (empty file if `targets` is empty).
fn write_target_pattern_file(path: &std::path::Path, targets: &[String]) -> std::io::Result<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);

    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)?;
        }
    }
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("targets");
    let tmp_path = path.with_file_name(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));

    let mut content = String::new();
    for t in targets {
        content.push_str(t);
        content.push('\n');
    }
    if let Err(err) = std::fs::write(&tmp_path, content) {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(err);
    }
    if let Err(err) = std::fs::rename(&tmp_path, path) {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(err);
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
struct DiffEnvResolved {
    base: String,
    head: Option<String>,
    base_snapshot: Option<String>,
    write_head_snapshot: Option<PathBuf>,
}

/// Resolves `--base`, `--head`, `--base-snapshot`, and `--write-head-snapshot`
/// using `--git-mq` (`MQ_*` env vars) and `--gha` (`GITHUB_*` env vars) defaults.
/// Explicit CLI flags always take precedence over environment defaults.
fn resolve_diff_env_defaults<F>(
    base: Option<String>,
    head: Option<String>,
    base_snapshot: Option<String>,
    write_head_snapshot: Option<PathBuf>,
    gha: bool,
    git_mq: bool,
    env_get: F,
) -> Result<DiffEnvResolved>
where
    F: Fn(&str) -> Option<String>,
{
    let non_empty = |k: &str| -> Option<String> {
        env_get(k).and_then(|v| {
            let t = v.trim();
            if t.is_empty() {
                None
            } else {
                Some(t.to_string())
            }
        })
    };

    let base = match base {
        Some(b) => b,
        None if git_mq => non_empty("MQ_BASE_SHA")
            .or_else(|| {
                if gha {
                    non_empty("GITHUB_BASE_REF").map(|r| format!("origin/{r}"))
                } else {
                    None
                }
            })
            .context("--git-mq requires --base or MQ_BASE_SHA")?,
        None if gha => non_empty("GITHUB_BASE_REF")
            .map(|r| format!("origin/{r}"))
            .context("--gha requires --base or GITHUB_BASE_REF")?,
        None => anyhow::bail!(
            "--base is required (or pass --gha in GitHub Actions or --git-mq in git-mq)"
        ),
    };

    let explicit_head = head.clone();
    let mq_head_sha = if git_mq {
        non_empty("MQ_HEAD_SHA")
    } else {
        None
    };

    let head = match head {
        Some(h) => Some(h),
        None if git_mq => Some(mq_head_sha.clone().unwrap_or_else(|| "HEAD".to_string())),
        None if gha => Some("HEAD".to_string()),
        None => None,
    };

    let base_snapshot = match base_snapshot {
        Some(s) => Some(s),
        None if git_mq => {
            if let Some(dir) = non_empty("MQ_BASE_LOCAL_BLOB_DIR") {
                Some(
                    PathBuf::from(dir)
                        .join("bazel-delta.bdlt")
                        .to_string_lossy()
                        .into_owned(),
                )
            } else if let Some(dir) = non_empty("MQ_LOCAL_BLOB_DIR") {
                Some(
                    PathBuf::from(dir)
                        .join(&base)
                        .join("bazel-delta.bdlt")
                        .to_string_lossy()
                        .into_owned(),
                )
            } else if let Some(dir) = non_empty("MQ_SNAPSHOT_DIR") {
                Some(
                    PathBuf::from(dir)
                        .join(format!("{base}.bdlt"))
                        .to_string_lossy()
                        .into_owned(),
                )
            } else {
                None
            }
        }
        None => None,
    };

    let write_head_snapshot = match write_head_snapshot {
        Some(p) => Some(p),
        None if git_mq => {
            let head_key = explicit_head.or(mq_head_sha);
            if let Some(dir) = non_empty("MQ_HEAD_LOCAL_BLOB_DIR") {
                Some(PathBuf::from(dir).join("bazel-delta.bdlt"))
            } else if let (Some(dir), Some(sha)) =
                (non_empty("MQ_LOCAL_BLOB_DIR"), head_key.as_ref())
            {
                Some(PathBuf::from(dir).join(sha).join("bazel-delta.bdlt"))
            } else if let (Some(dir), Some(sha)) =
                (non_empty("MQ_SNAPSHOT_DIR"), head_key.as_ref())
            {
                Some(PathBuf::from(dir).join(format!("{sha}.bdlt")))
            } else {
                None
            }
        }
        None => None,
    };

    Ok(DiffEnvResolved {
        base,
        head,
        base_snapshot,
        write_head_snapshot,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    fn env_from<'a>(pairs: &[(&'a str, &'a str)]) -> impl Fn(&str) -> Option<String> {
        let map: HashMap<String, String> = pairs
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect();
        move |k: &str| map.get(k).cloned()
    }

    #[test]
    fn git_mq_local_blob_dirs_take_priority() {
        let env = env_from(&[
            ("MQ_BASE_SHA", "aaa111"),
            ("MQ_HEAD_SHA", "bbb222"),
            ("MQ_BASE_LOCAL_BLOB_DIR", "/tmp/mq/local-blob/aaa111"),
            ("MQ_HEAD_LOCAL_BLOB_DIR", "/tmp/mq/local-blob/bbb222"),
            ("MQ_LOCAL_BLOB_DIR", "/tmp/mq/local-blob"),
            ("MQ_SNAPSHOT_DIR", "/tmp/mq/snaps"),
        ]);
        let r = resolve_diff_env_defaults(None, None, None, None, false, true, env).unwrap();
        assert_eq!(r.base, "aaa111");
        assert_eq!(r.head.as_deref(), Some("bbb222"));
        assert_eq!(
            r.base_snapshot.as_deref(),
            Some("/tmp/mq/local-blob/aaa111/bazel-delta.bdlt")
        );
        assert_eq!(
            r.write_head_snapshot,
            Some(PathBuf::from("/tmp/mq/local-blob/bbb222/bazel-delta.bdlt"))
        );
    }

    #[test]
    fn git_mq_local_blob_dir_fallback() {
        let env = env_from(&[
            ("MQ_BASE_SHA", "aaa111"),
            ("MQ_HEAD_SHA", "bbb222"),
            ("MQ_LOCAL_BLOB_DIR", "/tmp/mq/local-blob"),
            ("MQ_SNAPSHOT_DIR", "/tmp/mq/snaps"),
        ]);
        let r = resolve_diff_env_defaults(None, None, None, None, false, true, env).unwrap();
        assert_eq!(r.base, "aaa111");
        assert_eq!(r.head.as_deref(), Some("bbb222"));
        assert_eq!(
            r.base_snapshot.as_deref(),
            Some("/tmp/mq/local-blob/aaa111/bazel-delta.bdlt")
        );
        assert_eq!(
            r.write_head_snapshot,
            Some(PathBuf::from("/tmp/mq/local-blob/bbb222/bazel-delta.bdlt"))
        );
    }

    #[test]
    fn git_mq_snapshot_dir_fallback() {
        let env = env_from(&[
            ("MQ_BASE_SHA", "aaa111"),
            ("MQ_HEAD_SHA", "bbb222"),
            ("MQ_SNAPSHOT_DIR", "/tmp/mq/snaps"),
        ]);
        let r = resolve_diff_env_defaults(None, None, None, None, false, true, env).unwrap();
        assert_eq!(r.base, "aaa111");
        assert_eq!(r.head.as_deref(), Some("bbb222"));
        assert_eq!(
            r.base_snapshot.as_deref(),
            Some("/tmp/mq/snaps/aaa111.bdlt")
        );
        assert_eq!(
            r.write_head_snapshot,
            Some(PathBuf::from("/tmp/mq/snaps/bbb222.bdlt"))
        );
    }

    #[test]
    fn explicit_flags_override_git_mq_defaults() {
        let env = env_from(&[
            ("MQ_BASE_SHA", "aaa111"),
            ("MQ_HEAD_SHA", "bbb222"),
            ("MQ_BASE_LOCAL_BLOB_DIR", "/tmp/mq/local-blob/aaa111"),
            ("MQ_HEAD_LOCAL_BLOB_DIR", "/tmp/mq/local-blob/bbb222"),
        ]);
        let r = resolve_diff_env_defaults(
            Some("custom-base".into()),
            Some("custom-head".into()),
            Some("/custom/base.bdlt".into()),
            Some(PathBuf::from("/custom/head.bdlt")),
            false,
            true,
            env,
        )
        .unwrap();
        assert_eq!(r.base, "custom-base");
        assert_eq!(r.head.as_deref(), Some("custom-head"));
        assert_eq!(r.base_snapshot.as_deref(), Some("/custom/base.bdlt"));
        assert_eq!(
            r.write_head_snapshot,
            Some(PathBuf::from("/custom/head.bdlt"))
        );

        // N20: Partial override (`--head custom-head` with `MQ_HEAD_SHA` + `MQ_SNAPSHOT_DIR`)
        // MUST name the derived head snapshot after `custom-head`, NOT `MQ_HEAD_SHA`!
        let env_snap = env_from(&[
            ("MQ_BASE_SHA", "aaa111"),
            ("MQ_HEAD_SHA", "bbb222"),
            ("MQ_SNAPSHOT_DIR", "/tmp/mq/snaps"),
        ]);
        let r_partial = resolve_diff_env_defaults(
            None,
            Some("custom-head".into()),
            None,
            None,
            false,
            true,
            env_snap,
        )
        .unwrap();
        assert_eq!(
            r_partial.write_head_snapshot,
            Some(PathBuf::from("/tmp/mq/snaps/custom-head.bdlt"))
        );
    }

    #[test]
    fn git_mq_missing_base_errors() {
        let env = env_from(&[("MQ_HEAD_SHA", "bbb222")]);
        let err = resolve_diff_env_defaults(None, None, None, None, false, true, env).unwrap_err();
        assert!(err.to_string().contains("MQ_BASE_SHA"));
    }

    #[test]
    fn git_mq_head_defaults_to_head_without_writing_literal_head_blob() {
        let env = env_from(&[
            ("MQ_BASE_SHA", "aaa111"),
            ("MQ_LOCAL_BLOB_DIR", "/tmp/mq/local-blob"),
        ]);
        let r = resolve_diff_env_defaults(None, None, None, None, false, true, env).unwrap();
        assert_eq!(r.base, "aaa111");
        assert_eq!(r.head.as_deref(), Some("HEAD"));
        assert_eq!(
            r.base_snapshot.as_deref(),
            Some("/tmp/mq/local-blob/aaa111/bazel-delta.bdlt")
        );
        assert_eq!(r.write_head_snapshot, None);
    }
}
