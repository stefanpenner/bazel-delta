//! `bazel-delta diff` command spine: TGR1 fast path -> BDLT/Bazel Merkle diff -> output emit.

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result};
use clap::Args;
use tracing::info;

use bazel_delta::baseline::{ReverseIndex, resolve_all_skr1_paths, resolve_skr1_path};
use bazel_delta::bazel::{BazelQueryOptions, QueryMode, query_build_graph};
use bazel_delta::bzlmod::build_external_pushdown_query;
use bazel_delta::fs_atomic::write_atomic_bytes;
use bazel_delta::git::{
    self, VerifiedGitObject, canonicalize_file_changes, git_common_dir,
    git_name_status_with_gitlinks, resolve_git_objects_batch,
};
use bazel_delta::glob::matches_glob;
use bazel_delta::graph::{NodeId, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::label::parse_label;
use bazel_delta::policy::{
    BaselineMatch, SnapshotAdmission, WorkspaceScope, WorktreeProbe, admit_base_snapshot,
    capture_clean_attribution, discover_global_seeds, observe_git_revision_state,
    probe_git_worktree, resolve_baseline_match_against, resolve_expected_index_flags_with_scope,
    snapshot_flags_fingerprint_for_workspace, verify_clean_attribution_stable,
};
use bazel_delta::snapshot::{
    DiffFilter, Snapshot, SnapshotFormat, SnapshotProvenance, try_diff_snapshots,
};
use bazel_delta::tcb::{
    self, ChangeKind, DriftInput, LockChange, Skr1RawOutcome, TargetFilter, build_file_package,
    full_rebuild_patterns, target_matches_filter,
};
use bazel_delta::tgr1::{TGR1_TARGET_IS_MANUAL, Tgr1EvalRequest};

#[derive(Args, Debug)]
pub struct DiffArgs {
    /// Git base ref to diff against (e.g. `origin/main` or `HEAD~1`).
    /// Auto-inferred from `GITHUB_BASE_REF` when `--gha` is set, or `MQ_BASE_SHA` when `--git-mq` is set.
    #[arg(long)]
    pub base: Option<String>,

    /// Optional git head ref (defaults to working tree, `HEAD` when `--gha` is set,
    /// or `MQ_HEAD_SHA` / `HEAD` when `--git-mq` is set).
    #[arg(long)]
    pub head: Option<String>,

    /// GitHub Actions mode: auto-infer `--base`/`--head` from GitHub Actions env vars.
    #[arg(long)]
    pub gha: bool,

    /// `git-mq` mode: auto-infer `--base`, `--head`, `--base-snapshot`, and
    /// `--write-head-snapshot` from `MQ_BASE_SHA`, `MQ_HEAD_SHA`, and
    /// `MQ_BASE_LOCAL_BLOB_DIR`/`MQ_HEAD_LOCAL_BLOB_DIR` (or `MQ_LOCAL_BLOB_DIR` / `MQ_SNAPSHOT_DIR`).
    #[arg(long = "git-mq")]
    pub git_mq: bool,

    /// Path to the Bazel workspace root.
    #[arg(short = 'w', long = "workspacePath", default_value = ".")]
    pub workspace_path: PathBuf,

    /// Path to the bazel binary.
    #[arg(short = 'b', long = "bazelPath", default_value = "bazel")]
    pub bazel_path: String,

    /// Bazel query expression for the target universe.
    #[arg(short = 'q', long, default_value = "//...:*")]
    pub query: String,

    /// Use `bazel cquery` (configuration & platform-aware `select()` resolution).
    #[arg(long)]
    pub cquery: bool,

    /// Target platform label for `--cquery`.
    #[arg(long)]
    pub platforms: Option<String>,

    /// Filter by rule class (supports leading/trailing `*`, e.g. `*_test`).
    #[arg(long = "rule-class", value_delimiter = ',')]
    pub rule_classes: Vec<String>,

    /// Exclude targets with any of these tags (e.g. `manual`).
    #[arg(long = "exclude-tag", value_delimiter = ',')]
    pub exclude_tags: Vec<String>,

    /// Optional base snapshot path or HTTP(S) URL loaded concurrently while Bazel runs.
    #[arg(long = "base-snapshot")]
    pub base_snapshot: Option<String>,

    /// Atomically write the HEAD `.bdlt` snapshot from this same Bazel query to `<path>`.
    #[arg(long = "write-head-snapshot")]
    pub write_head_snapshot: Option<PathBuf>,

    /// Write sorted, deduplicated affected target labels (one per line) to `<path>`
    /// for `bazel test --target_pattern_file=<path>`.
    #[arg(long = "target-pattern-file")]
    pub target_pattern_file: Option<PathBuf>,

    /// Repeatable glob: if any changed file in the Git diff matches, emit `//...`
    /// and set `full_rebuild: true` in `--json` output.
    #[arg(long = "full-if")]
    pub full_if: Vec<String>,

    /// Include targets tagged `manual` (excluded by default to match Bazel `//...` semantics).
    #[arg(long)]
    pub include_manual: bool,

    /// Repeatable `test_suite` label(s) (e.g. `//rbe:verify_matrix`) whose transitive member
    /// targets bypass default `manual` exclusion so only affected suite members are returned.
    #[arg(long = "include-suite")]
    pub include_suites: Vec<String>,

    /// Optional SKR1 reverse-index file (`.skr1` / `.skr1.zst`) or `.git/mq/cache` dir
    /// for zero-Bazel `< 1 ms` impact calculation (falls back cleanly on miss).
    #[arg(long = "skr1")]
    pub skr1: Option<PathBuf>,

    /// Optional expected SKR1 flags fingerprint (defaults to `MQ_SKR1_FLAGS_HASH` if set).
    #[arg(long = "flags-hash")]
    pub flags_hash: Option<String>,

    /// Output structured JSON (`changed_files`, `changed_external_repos`, `impacted_targets`, `full_rebuild`).
    #[arg(long)]
    pub json: bool,
}


struct DiffOutput {
    changed_files: Vec<String>,
    changed_external_repos: Vec<String>,
    impacted_targets: Vec<String>,
    target_tags: serde_json::Value,
    full_rebuild: bool,
    full_rebuild_triggers: Vec<serde_json::Value>,
    global_seed_triggers: Vec<String>,
    base_snapshot_hit: bool,
    skr1_fast_path: bool,
}

pub fn run_diff(args: DiffArgs) -> Result<()> {
    let t0 = Instant::now();
    let mut exclude_tags = args.exclude_tags;
    if !args.include_manual && !exclude_tags.iter().any(|t| t == "manual") {
        exclude_tags.push("manual".to_string());
    }
    let explicit_write_head_snapshot = args.write_head_snapshot.is_some()
        || (args.git_mq
            && std::env::var("MQ_HEAD_LOCAL_BLOB_DIR")
                .ok()
                .is_some_and(|v| !v.trim().is_empty()));
    let resolved = resolve_diff_env_defaults(
        args.base,
        args.head,
        args.base_snapshot,
        args.write_head_snapshot,
        args.gha,
        args.git_mq,
        |k| std::env::var(k).ok(),
    )?;

    let ws_seeds = discover_global_seeds(&args.workspace_path);
    let mut extra_full_globs = args.full_if.clone();
    extra_full_globs.extend(ws_seeds.posix_paths);

    // Resolve and freeze Git endpoints + workspace scope CONCURRENTLY at command entry:
    // rejects empty, option-shaped, or unresolvable refs before any engine invokes `git diff`.
    if let Some(h) = resolved.head.as_deref()
        && h.trim().is_empty()
    {
        anyhow::bail!("explicit --head revision must not be empty");
    }
    let (ws_scope, mut batch_objs) = std::thread::scope(|s| {
        let h_probe = s.spawn(|| match probe_git_worktree(&args.workspace_path) {
            WorktreeProbe::InsideWorkTree { scope, .. } => scope,
            WorktreeProbe::NotGit => WorkspaceScope::NotGit,
            WorktreeProbe::Unavailable(reason) => WorkspaceScope::Invalid(reason),
        });
        let h_objs = s.spawn(|| {
            resolve_git_objects_batch(
                &args.workspace_path,
                &[Some(resolved.base.as_str()), resolved.head.as_deref()],
            )
        });
        let sc = h_probe
            .join()
            .unwrap_or_else(|_| WorkspaceScope::Invalid("probe panicked".into()));
        let objs = h_objs.join().unwrap_or_else(|_| vec![None, None]);
        (sc, objs)
    });
    let head_obj = batch_objs.pop().flatten();
    let base_obj = batch_objs.pop().flatten().ok_or_else(|| {
        anyhow::anyhow!("failed to resolve verified Git base revision `{}`", resolved.base)
    })?;
    let frozen_head: Option<String> = match resolved.head.as_deref() {
        Some(h) => Some(
            head_obj
                .ok_or_else(|| anyhow::anyhow!("failed to resolve verified Git head revision `{h}`"))?
                .oid,
        ),
        None => None,
    };

    let out = if let Some(fast) = try_tgr1_fast_path(
        &args.workspace_path,
        &ws_scope,
        &base_obj,
        frozen_head.as_deref(),
        args.git_mq,
        explicit_write_head_snapshot,
        &args.query,
        args.platforms.as_deref(),
        &args.rule_classes,
        &exclude_tags,
        &args.full_if,
        &extra_full_globs,
        args.include_manual,
        &args.include_suites,
        args.skr1,
        args.flags_hash,
        t0,
    ) {
        fast
    } else {
        diff_via_bazel(
            &args.workspace_path,
            &args.bazel_path,
            &base_obj.oid,
            frozen_head.as_deref(),
            resolved.base_snapshot,
            resolved.write_head_snapshot,
            args.query,
            args.cquery,
            args.platforms,
            &args.rule_classes,
            &exclude_tags,
            &args.full_if,
            &extra_full_globs,
            &ws_seeds.paths,
            args.include_manual,
            &args.include_suites,
            args.json,
            t0,
        )?
    };

    emit_diff_output(&out, args.target_pattern_file.as_deref(), args.json)
}

#[allow(clippy::too_many_arguments)]
fn try_tgr1_fast_path(
    workspace_path: &Path,
    ws_scope: &WorkspaceScope,
    base_obj: &VerifiedGitObject,
    frozen_head: Option<&str>,
    git_mq: bool,
    explicit_write_head_snapshot: bool,
    query: &str,
    platforms: Option<&str>,
    rule_classes: &[String],
    exclude_tags: &[String],
    full_if: &[String],
    extra_full_globs: &[String],
    include_manual: bool,
    include_suites: &[String],
    skr1: Option<PathBuf>,
    flags_hash: Option<String>,
    t0: Instant,
) -> Option<DiffOutput> {
    let frozen_base = base_obj.oid.as_str();
    // Zero-Bazel TGR1 fast path (explicit `--skr1` or auto-discovered `.git/mq/{cache,analysis-cache}`).
    // Legacy `.skr1` files auto-convert into `Tgr1Index` inside `ReverseIndex::read_from_path`.
    let auto_skr1_candidates: Vec<PathBuf> = if let Some(p) = skr1 {
        let all = resolve_all_skr1_paths(&p);
        if all.is_empty() { vec![p] } else { all }
    } else if git_mq {
        discover_mq_skr1_candidates(workspace_path)
    } else {
        Vec::new()
    };
    let effective_flags_hash = resolve_expected_index_flags_with_scope(
        ws_scope,
        flags_hash,
        std::env::var("MQ_SKR1_FLAGS_HASH").ok(),
        platforms,
    );
    let workspace_wide_query = matches!(query.trim(), "//..." | "//...:*");
    let needs_exact_patterns = !rule_classes.is_empty()
        || exclude_tags.iter().any(|t| t != "manual")
        || include_manual;
    // Only bypass TGR1 when the caller explicitly asked to write a head snapshot;
    // implicit `--git-mq` `MQ_LOCAL_BLOB_DIR` / `MQ_SNAPSHOT_DIR` paths are fallback caches.
    if explicit_write_head_snapshot || !workspace_wide_query || auto_skr1_candidates.is_empty() {
        return None;
    }
    // Overlap `git diff --raw` with decoding the primary TGR1 index!
    let (diff_res, first_rev_idx) = std::thread::scope(|s| {
        let h_diff = s.spawn(|| git_name_status_with_gitlinks(workspace_path, frozen_base, frozen_head));
        let h_idx = s.spawn(|| ReverseIndex::read_from_path(&auto_skr1_candidates[0]).ok());
        let d = h_diff
            .join()
            .unwrap_or_else(|_| Err(anyhow::anyhow!("git diff thread panicked")));
        let idx = h_idx.join().ok().flatten();
        (d, idx)
    });
    if let Ok((pr_changes, gitlink_paths)) = diff_res
        && let Ok(canon_pr) = canonicalize_file_changes(&pr_changes)
        && let Ok(lock_change) = if canon_pr
            .iter()
            .any(|c| c.path.as_str() == "MODULE.bazel.lock")
        {
            git::diff_bzlmod_lockfile_strict(workspace_path, frozen_base, frozen_head)
        } else {
            Ok(LockChange::Unchanged)
        }
    {
        let mut full_triggers = Vec::new();
        for ch in &canon_pr {
            if let Some(pat) = full_if.iter().find(|pat| matches_glob(pat, ch.path.as_str())) {
                full_triggers.push(serde_json::json!({ "file": ch.path.as_str(), "pattern": pat }));
            }
        }
        // P0-02: Any added, deleted, modified, or replaced submodule gitlink (`160000`) can
        // alter arbitrary files/headers/BUILD files beneath the submodule -> force full rebuild!
        for gl in &gitlink_paths {
            full_triggers.push(serde_json::json!({
                "file": gl,
                "pattern": "gitlink_submodule_change"
            }));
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

        let mut first_idx_slot = first_rev_idx;
        for (cand_i, skr1_path) in auto_skr1_candidates.iter().enumerate() {
            let rev_idx = if cand_i == 0 {
                let Some(idx) = first_idx_slot.take() else {
                    continue;
                };
                idx
            } else {
                let Ok(idx) = ReverseIndex::read_from_path(skr1_path) else {
                    continue;
                };
                idx
            };
            // Workspace-wide diff requires complete universe + target metadata.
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
            let tgr1_idx = &rev_idx.index;
            let (eval_base_sha, drift_vec) =
                match resolve_baseline_match_against(workspace_path, tgr1_idx.baseline_sha(), base_obj)
                {
                    BaselineMatch::Exact { eval_base_sha } => (eval_base_sha, Some(Vec::new())),
                    BaselineMatch::Stale {
                        stored_oid,
                        target_oid,
                    } => {
                        let d = git_name_status_with_gitlinks(
                            workspace_path,
                            &stored_oid,
                            Some(&target_oid),
                        )
                        .and_then(|(dc, gl)| {
                            if !gl.is_empty() {
                                anyhow::bail!("submodule gitlink drift: {gl:?}");
                            }
                            canonicalize_file_changes(&dc)
                        });
                        match d {
                            Ok(dc) => (target_oid, Some(dc)),
                            Err(err) => {
                                info!(
                                    skr1 = %skr1_path.display(),
                                    error = %err,
                                    "failed to compute reverse-index drift; refusing stale candidate"
                                );
                                (target_oid, None)
                            }
                        }
                    }
                    BaselineMatch::Unavailable(reason) => {
                        info!(
                            skr1 = %skr1_path.display(),
                            reason = %reason,
                            "reverse-index baseline identity unavailable; skipping candidate"
                        );
                        continue;
                    }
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
                let req = Tgr1EvalRequest {
                    base_sha: &eval_base_sha,
                    pr_flags_hash: pr_flags,
                    require_flags_match: effective_flags_hash.is_some(),
                    allow_stale_drift_widening: true,
                    drift: drift_input,
                    pr_changes: &canon_pr,
                    lock: &lock_change,
                    extra_full_globs,
                    include_suites,
                    needs_exact_patterns,
                    base_sha_mq_mode: false,
                };
                tgr1_idx.eval_raw(&req)
            };
            if let Skr1RawOutcome::Resolved {
                raw_target_ids,
                wildcards,
                full_rebuild: is_full,
                ..
            } = outcome
            {
                let suite_members: rustc_hash::FxHashSet<u32> =
                    tgr1_idx.expand_suites(include_suites).into_iter().collect();
                let allow_manual = |lbl: &str| {
                    tgr1_idx
                        .target_id(lbl)
                        .is_some_and(|tid| suite_members.contains(&tid))
                };
                let tcb_filter = TargetFilter {
                    rule_classes,
                    include_tags: &[],
                    exclude_tags,
                    allow_manual_label: &allow_manual,
                    drop_test_suites: !include_suites.is_empty(),
                };
                let mut target_tags_map = serde_json::Map::new();
                let impacted_targets: Vec<String> = if is_full {
                    full_rebuild_patterns(include_suites)
                } else {
                    let mut out = std::collections::BTreeSet::new();
                    for w in wildcards {
                        out.insert(w);
                    }
                    for tid in raw_target_ids {
                        let t = &tgr1_idx.targets()[tid as usize];
                        let is_manual = (t.flags & TGR1_TARGET_IS_MANUAL) != 0;
                        if !t.label.starts_with("//") {
                            continue;
                        }
                        if !include_manual && is_manual && !suite_members.contains(&tid) {
                            continue;
                        }
                        if !target_matches_filter(&t.label, &t.rule_class, &t.tags, &tcb_filter) {
                            continue;
                        }
                        let clean_tags: Vec<String> = t
                            .tags
                            .iter()
                            .filter(|tag| !tag.starts_with("skr1:suite="))
                            .cloned()
                            .collect();
                        if !clean_tags.is_empty() {
                            target_tags_map.insert(
                                t.label.clone(),
                                serde_json::json!(clean_tags),
                            );
                        }
                        out.insert(t.label.clone());
                    }
                    out.into_iter().collect()
                };
                info!(
                    targets = impacted_targets.len(),
                    elapsed_us = t0.elapsed().as_micros(),
                    format = rev_idx.format_name(),
                    skr1 = %skr1_path.display(),
                    "resolved diff via reverse-index fast path (0 Bazel calls)"
                );
                let changed_files: Vec<String> =
                    pr_changes.iter().map(|c| c.path.clone()).collect();
                return Some(DiffOutput {
                    changed_files,
                    changed_external_repos: changed_repos_for_json,
                    impacted_targets,
                    target_tags: serde_json::Value::Object(target_tags_map),
                    full_rebuild: is_full || !full_triggers.is_empty(),
                    full_rebuild_triggers: full_triggers,
                    global_seed_triggers,
                    base_snapshot_hit: false,
                    skr1_fast_path: true,
                });
            } else if let Skr1RawOutcome::Fallback(reason) = outcome {
                info!(skr1 = %skr1_path.display(), reason = %reason, "SKR1 candidate fell back");
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn diff_via_bazel(
    workspace_path: &Path,
    bazel_path: &str,
    base: &str,
    head: Option<&str>,
    base_snapshot: Option<String>,
    write_head_snapshot: Option<PathBuf>,
    query: String,
    cquery: bool,
    platforms: Option<String>,
    rule_classes: &[String],
    exclude_tags: &[String],
    full_if: &[String],
    extra_full_globs: &[String],
    default_seeds: &[PathBuf],
    include_manual: bool,
    include_suites: &[String],
    json: bool,
    t0: Instant,
) -> Result<DiffOutput> {
    let workspace_path = workspace_path.to_path_buf();
    let bazel_path = bazel_path.to_string();
    let base = base.to_string();
    let head = head.map(str::to_string);
    let rule_classes = rule_classes.to_vec();
    let exclude_tags = exclude_tags.to_vec();
    let default_seeds = default_seeds.to_vec();
    let include_suites = include_suites.to_vec();
    let needs_exact_patterns = !rule_classes.is_empty()
        || exclude_tags.iter().any(|t| t != "manual")
        || include_manual;
    // Load optional base snapshot concurrently while git + Bazel run.
    let base_snap_handle = base_snapshot.map(|src| {
        std::thread::spawn(move || load_snapshot_from_path_or_url(&src))
    });
    // Defer `git status` checkout/cleanliness inspection until TGR1 misses or is skipped.
    // Endpoints are ALREADY resolved & frozen at command entry (P1-13).
    let rev_state =
        observe_git_revision_state(&workspace_path, Some(&base), head.as_deref());
    let frozen_base = base;
    let frozen_head = head;

    // Strict Git adapter (never fall back to lossy `git::changed_files` on parse failure).
    let (raw_git_changes, gitlink_paths) =
        git_name_status_with_gitlinks(&workspace_path, &frozen_base, frozen_head.as_deref())
            .context("failed to read strict git diff --name-status -z")?;
    let canon_changes = canonicalize_file_changes(&raw_git_changes)
        .context("failed to canonicalize git diff paths")?;
    let changed_files: Vec<String> = canon_changes
        .iter()
        .map(|c| c.path.as_str().to_string())
        .collect();
    let lock_change = if canon_changes
        .iter()
        .any(|c| c.path.as_str() == "MODULE.bazel.lock")
    {
        git::diff_bzlmod_lockfile_strict(&workspace_path, &frozen_base, frozen_head.as_deref())?
    } else {
        LockChange::Unchanged
    };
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
    // P0-02: Any submodule gitlink change forces full rebuild (descendants may hold headers/BUILD).
    for gl in &gitlink_paths {
        full_rebuild_triggers.push(serde_json::json!({
            "file": gl,
            "pattern": "gitlink_submodule_change"
        }));
    }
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

    // When live Bazel queries a checkout that differs from explicit `--head` and
    // changes exist, fail closed to full rebuild so targets added in `--head` aren't missed.
    if frozen_head.is_some() && !rev_state.head_matches_checkout && !canon_changes.is_empty() {
        full_rebuild_triggers.push(serde_json::json!({
            "file": frozen_head.as_deref().unwrap_or(""),
            "pattern": "checkout_head_mismatch"
        }));
    }
    let full_rebuild = !full_rebuild_triggers.is_empty();
    let pre_head_attr = if rev_state.head_matches_checkout {
        capture_clean_attribution(&workspace_path, false)
    } else {
        None
    };
    let snap_flags_hash =
        snapshot_flags_fingerprint_for_workspace(&workspace_path, cquery, platforms.as_deref());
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
            let post_head_sha =
                verify_clean_attribution_stable(&workspace_path, pre_head_attr.as_deref(), false);
            let mut head_snap = Snapshot::from_graph(&graph, &hashes, true);
            head_snap.provenance = Some(SnapshotProvenance {
                workspace_clean: !post_head_sha.is_empty(),
                base_sha: post_head_sha,
                query_expr: query_for_prov.clone(),
                flags_hash: snap_flags_hash.clone(),
                partial_keep_going: graph.partial_keep_going,
            });
            head_snap
                .write_to_path_atomic(snap_path, SnapshotFormat::Binary)
                .with_context(|| {
                    format!("failed to write head snapshot to {}", snap_path.display())
                })?;
        }
        // P2-22: Full-rebuild branch does not admit/use `base_snapshot`; report `false`.
        let _ = base_snap_handle.and_then(|h| h.join().ok().flatten());
        (full_rebuild_patterns(&include_suites), false)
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
        // Single admission gate for both snapshot usability and deleted-glob suppression.
        let (base_snap, trusted_base_snapshot) = match raw_base_snap {
            Some(s) => match admit_base_snapshot(
                &opts.workspace_path,
                &s,
                &frozen_base,
                &query_for_prov,
                &snap_flags_hash,
            ) {
                SnapshotAdmission::TrustedExact => (Some(s), true),
                SnapshotAdmission::UnauthenticatedLegacy => (Some(s), false),
                SnapshotAdmission::Rejected(reason) => {
                    info!(reason = %reason, "rejected base snapshot provenance");
                    (None, false)
                }
            },
            None => (None, false),
        };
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
                        // Adding/deleting/type-changing a BUILD file alters package
                        // boundaries for parent recursive `glob(...)` even when the new
                        // BUILD file is itself indexed as a source node in the head graph.
                        if kind != ChangeKind::Modified {
                            let mut cur = std::path::Path::new(pkg).parent();
                            while let Some(d) = cur {
                                let ps = bazel_delta::label::posix_path(&d.to_string_lossy()).into_owned();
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
                    // Deleted/Added/TypeChanged path missing from head graph
                    // (e.g., deleted globbed source!) -> conservatively seed containing
                    // or nearest existing ancestor package rules!
                    if !in_graph && kind != ChangeKind::Modified {
                        let mut cur = std::path::Path::new(f).parent();
                        while let Some(d) = cur {
                            let ps = bazel_delta::label::posix_path(&d.to_string_lossy()).into_owned();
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
                // If any changed external repo matched 0 targets in the graph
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
            let post_head_sha = verify_clean_attribution_stable(
                &opts.workspace_path,
                pre_head_attr.as_deref(),
                false,
            );
            let mut head_snap = Snapshot::from_graph(&graph, &hashes, true);
            head_snap.provenance = Some(SnapshotProvenance {
                workspace_clean: !post_head_sha.is_empty(),
                base_sha: post_head_sha,
                query_expr: query_for_prov.clone(),
                flags_hash: snap_flags_hash.clone(),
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

    Ok(DiffOutput {
        changed_files,
        changed_external_repos: changed_repos,
        impacted_targets,
        target_tags: serde_json::to_value(target_tags)?,
        full_rebuild,
        full_rebuild_triggers,
        global_seed_triggers,
        base_snapshot_hit,
        skr1_fast_path: false,
    })
}

fn emit_diff_output(
    out: &DiffOutput,
    target_pattern_file: Option<&Path>,
    json: bool,
) -> Result<()> {
    if let Some(pattern_file) = target_pattern_file {
        write_target_pattern_file(pattern_file, &out.impacted_targets).with_context(|| {
            format!(
                "failed to write target pattern file to {}",
                pattern_file.display()
            )
        })?;
    }
    if json {
        let mut obj = serde_json::json!({
            "changed_files": out.changed_files,
            "changed_external_repos": out.changed_external_repos,
            "impacted_targets": out.impacted_targets,
            "target_tags": out.target_tags,
            "full_rebuild": out.full_rebuild,
            "full_rebuild_triggers": out.full_rebuild_triggers,
            "global_seed_triggers": out.global_seed_triggers,
            "base_snapshot_hit": out.base_snapshot_hit,
        });
        if out.skr1_fast_path {
            obj["skr1_fast_path"] = serde_json::Value::Bool(true);
        }
        println!("{}", serde_json::to_string_pretty(&obj)?);
    } else {
        for t in &out.impacted_targets {
            println!("{t}");
        }
    }
    Ok(())
}


pub(crate) fn discover_mq_cache_dir(workspace: &Path) -> Option<PathBuf> {
    let cache = git_common_dir(workspace)?.join("mq").join("cache");
    cache.exists().then_some(cache)
}

pub(crate) fn discover_mq_skr1_candidates(workspace: &std::path::Path) -> Vec<PathBuf> {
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
    let Some(common) = git_common_dir(workspace) else {
        return out;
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
                && let Ok(resolved) = resolve_skr1_path(&e.path())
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

/// Atomically writes Bazel target patterns (one per line) for `--target_pattern_file`.
pub(crate) fn write_target_pattern_file(path: &Path, targets: &[String]) -> std::io::Result<()> {
    let mut buf = String::with_capacity(targets.len() * 32);
    for t in targets {
        buf.push_str(t);
        buf.push('\n');
    }
    write_atomic_bytes(path, buf.as_bytes())
}

#[derive(Debug)]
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
