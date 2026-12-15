use std::path::PathBuf;
use std::time::Instant;

use anyhow::{Context, Result};
use clap::{Parser, Subcommand, ValueEnum};
use tracing::info;

use bazel_delta::bazel::{BazelQueryOptions, QueryMode, discover_default_seeds, query_build_graph};
use bazel_delta::bzlmod::build_external_pushdown_query;
use bazel_delta::git;
use bazel_delta::glob::matches_glob;
use bazel_delta::graph::{NodeId, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::label::parse_label;
use bazel_delta::mq_impact::{ImpactRequest, MqImpactConfig, build_file_package, run_mq_impact};
use bazel_delta::snapshot::{DiffFilter, Snapshot, SnapshotFormat, diff_snapshots};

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
        #[arg(short = 'q', long, default_value = "//...")]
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

        /// Repeatable target labels excluded from `affected` overlap checks.
        #[arg(long = "exclude-affected")]
        exclude_affected: Vec<String>,

        /// Repeatable workspace-relative path globs that force a `structural` barrier.
        #[arg(long = "barrier-path")]
        barrier_paths: Vec<String>,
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

    /// Inspect metadata and statistics of a hash snapshot file.
    Inspect {
        /// Snapshot file path.
        snapshot: PathBuf,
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
            let snapshot = Snapshot::from_graph(&graph, &hashes, !include_all_targets);
            snapshot
                .write_to_path(&output, format.into())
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
            if !include_manual && !exclude_tags.iter().any(|t| t == "manual") {
                exclude_tags.push("manual".to_string());
            }
            let t0 = Instant::now();
            let s1 = Snapshot::read_from_path(&starting_hashes)
                .with_context(|| format!("failed to read {}", starting_hashes.display()))?;
            let s2 = Snapshot::read_from_path(&final_hashes)
                .with_context(|| format!("failed to read {}", final_hashes.display()))?;

            let filter = DiffFilter {
                target_kinds: vec![TargetKind::Rule],
                rule_classes,
                include_tags,
                exclude_tags,
                allow_manual_labels: Default::default(),
            };
            let diff = diff_snapshots(&s1, &s2, &filter);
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
                changed_files.extend(git::changed_files(
                    &workspace_path,
                    &base,
                    git_head.as_deref(),
                )?);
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
                if let Some(&id) = graph.path_to_source_node.get(&norm) {
                    seed_nodes.push(id);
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

            let t0 = Instant::now();
            // Load optional base snapshot concurrently while git + Bazel run.
            let base_snap_handle = base_snapshot.map(|src| {
                std::thread::spawn(move || load_snapshot_from_path_or_url(&src))
            });

            let changed_files = git::changed_files(&workspace_path, &base, head.as_deref())?;
            let changed_repos =
                git::diff_bzlmod_lockfile(&workspace_path, &base, head.as_deref())?;

            let full_rebuild_triggers: Vec<serde_json::Value> = changed_files
                .iter()
                .filter_map(|f| {
                    full_if
                        .iter()
                        .find(|pat| matches_glob(pat, f))
                        .map(|pat| serde_json::json!({ "file": f, "pattern": pat }))
                })
                .collect();
            let full_rebuild = !full_rebuild_triggers.is_empty();
            let global_seed_triggers: Vec<String> = changed_files
                .iter()
                .filter(|f| matches!(f.as_str(), ".bazelversion" | ".bazelrc" | "MODULE.bazel"))
                .cloned()
                .collect();

            let mut target_tags: std::collections::BTreeMap<String, Vec<String>> =
                std::collections::BTreeMap::new();
            let (impacted_targets, base_snapshot_hit): (Vec<String>, bool) = if full_rebuild {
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
                            seed_filepaths: Vec::new(),
                            workspace_root: Some(opts.workspace_path.clone()),
                            bzlmod_digests: None,
                            cache_path: None,
                        },
                    )?;
                    let head_snap = Snapshot::from_graph(&graph, &hashes, true);
                    head_snap
                        .write_to_path_atomic(snap_path, SnapshotFormat::Binary)
                        .with_context(|| {
                            format!("failed to write head snapshot to {}", snap_path.display())
                        })?;
                }
                let base_snapshot_hit = base_snap_handle
                    .and_then(|h| h.join().ok().flatten())
                    .is_some();
                (vec!["//...".to_string()], base_snapshot_hit)
            } else {
                let global_seed_changed = !global_seed_triggers.is_empty();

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
                let base_snap = base_snap_handle.and_then(|h| h.join().ok().flatten());
                let base_snapshot_hit = base_snap.is_some();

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
                    for f in &changed_files {
                        if let Some(&id) = graph.path_to_source_node.get(f) {
                            seeds.push(id);
                        }
                        // When no base snapshot is available, editing `pkg/BUILD.bazel` or
                        // `pkg/BUILD` (e.g. changing `copts`) doesn't create a rule->BUILD dep
                        // edge, so conservatively seed all rules in `pkg`.
                        // When `base_snap` IS present, `diff_snapshots` compares exact per-rule
                        // intrinsic & transitive Merkle hashes, avoiding false invalidation of
                        // untouched sibling targets in `pkg/BUILD.bazel`.
                        if !base_snapshot_hit {
                            if let Some(pkg) = build_file_package(f) {
                                seeds.extend(graph.rules_in_package(pkg));
                            }
                        }
                    }
                    if !changed_repos.is_empty() {
                        for (i, node) in graph.nodes.iter().enumerate() {
                            let lbl = graph.interner.resolve(node.label);
                            if let Some(parsed) = parse_label(lbl) {
                                if !parsed.is_main_repo() {
                                    let repo = parsed.repo;
                                    let last_seg =
                                        repo.rsplit_once('+').map(|(_, s)| s).unwrap_or(repo);
                                    let base_seg = repo.split(['+', '~']).next().unwrap_or(repo);
                                    if changed_repos
                                        .iter()
                                        .any(|r| r == repo || r == last_seg || r == base_seg)
                                    {
                                        seeds.push(NodeId(i as u32));
                                    }
                                }
                            }
                        }
                    }
                    graph.reverse_deps(&seeds)
                };

                let mut targets: Vec<String> = impacted_ids
                    .into_iter()
                    .filter_map(|id| {
                        let node = &graph.nodes[id.0 as usize];
                        if node.kind != TargetKind::Rule {
                            return None;
                        }
                        let rc = node
                            .rule_class
                            .map(|s| graph.interner.resolve(s))
                            .unwrap_or("");
                        if !rule_classes.is_empty() {
                            let matched = rule_classes.iter().any(|pat| {
                                if let Some(suf) = pat.strip_prefix('*') {
                                    rc.ends_with(suf)
                                } else if let Some(pre) = pat.strip_suffix('*') {
                                    rc.starts_with(pre)
                                } else {
                                    pat == rc
                                }
                            });
                            if !matched {
                                return None;
                            }
                        } else if !include_suites.is_empty() && rc == "test_suite" {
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
                        let label = graph.label_of(id).to_owned();
                        if json {
                            let tags: Vec<String> = node
                                .tags
                                .iter()
                                .map(|&t| graph.interner.resolve(t).to_owned())
                                .collect();
                            if !tags.is_empty() {
                                target_tags.insert(label.clone(), tags);
                            }
                        }
                        Some(label)
                    })
                    .collect();

                if base_snap.is_some() || write_head_snapshot.is_some() {
                    let hashes = compute_graph_hashes(
                        &graph,
                        &HashConfig {
                            seed_filepaths: Vec::new(),
                            workspace_root: Some(opts.workspace_path.clone()),
                            bzlmod_digests: None,
                            cache_path: None,
                        },
                    )?;
                    let head_snap = Snapshot::from_graph(&graph, &hashes, true);

                    if let Some(ref base_snap) = base_snap {
                        let filter = DiffFilter {
                            target_kinds: vec![TargetKind::Rule],
                            rule_classes: rule_classes.clone(),
                            include_tags: Vec::new(),
                            exclude_tags: exclude_tags.clone(),
                            allow_manual_labels: suite_member_labels,
                        };
                        let snap_diff = diff_snapshots(base_snap, &head_snap, &filter);
                        for lbl in snap_diff.impacted() {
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
        } => {
            let t0 = Instant::now();
            let req: ImpactRequest = serde_json::from_reader(std::io::stdin())
                .context("failed to parse git-mq ImpactRequest JSON from stdin")?;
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
            let resp = run_mq_impact(&bazel_path, &workspace_path, &cfg, &req)?;
            info!(
                items = resp.results.len(),
                elapsed_ms = t0.elapsed().as_millis(),
                "computed git-mq batch impact"
            );
            println!("{}", serde_json::to_string(&resp)?);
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
                CacheKeyKind::Snapshot => ("snap", "bdlt2"),
                CacheKeyKind::Stat => ("stat", "bdlc2"),
            };
            println!("bazel-delta-{prefix}-{ver}-{schema}-{slug}-{resolved_ref}");
        }

        Commands::Inspect { snapshot } => {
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

    Ok(())
}

/// Uploads a generated snapshot file to an HTTP(S) URL via `curl -fsSL -T`.
/// Honors optional `BAZEL_DELTA_UPLOAD_HEADER` (e.g. `Authorization: Bearer ...`).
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
        let tmp = std::env::temp_dir().join(format!(
            "bazel-delta-base-{}.bdlt",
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
            let head_key = mq_head_sha.or(explicit_head);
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
