//! Fast single-query `git-mq` batch impact analyzer (`ImpactRequest` / `ImpactResponse` v1).
//!
//! Replaces 15-65 sequential `bazel query` CLI invocations per merge-queue batch with ONE
//! streaming `bazel query --output=streamed_proto` + in-memory CSR `rdeps` BFS across all
//! candidate changes in `< 2 ms`.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

use anyhow::{Context, Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::bazel::{BazelQueryOptions, query_build_graph};
use crate::graph::{BuildGraph, NodeId, TargetKind};
use crate::label::parse_label;
use crate::policy::{discover_global_seeds, extract_explicit_universe_suites};
use crate::tcb::{
    self, CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, MqTargetMeta,
    Skr1RawOutcome, classify_mq_item, precheck_mq_path, validate_mq_item_paths,
};
use crate::tgr1::{
    TGR1_FEAT_FILE_DEPS, TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE,
    TGR1_TARGET_IS_MANUAL, TGR1_TARGET_IS_MQ_ALWAYS_VERIFY, TGR1_TARGET_IS_MQ_BARRIER,
    TGR1_TARGET_IS_MQ_IGNORE_AFFECTED, TGR1_TARGET_IS_TEST, TGR1_TARGET_IS_TEST_SUITE,
    Tgr1EvalRequest, Tgr1Index,
};

pub use crate::tcb::{BarrierClass, ImpactMode, ItemImpact};

/// Optional explicit per-file Git status (`A`/`M`/`D`/`R`/`T`) for a candidate change.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactFileChange {
    pub status: String,
    pub path: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactChange {
    pub id: String,
    pub paths: Vec<String>,
    #[serde(default)]
    pub file_changes: Vec<ImpactFileChange>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactRequest {
    pub schema_version: u32,
    #[serde(default)]
    pub base_sha: String,
    #[serde(default)]
    pub changes: Vec<ImpactChange>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactResponse {
    pub schema_version: u32,
    pub results: BTreeMap<String, ItemImpact>,
}

#[derive(Debug, Clone, Default)]
pub struct MqImpactConfig {
    pub universe: Vec<String>,
    pub always_verify: Vec<String>,
    pub exclude_affected: Vec<String>,
    pub barrier_paths: Vec<String>,
    /// Bazel query expression used to ingest the workspace graph (defaults to `"//...:*"`).
    pub query_expression: String,
}

/// Extract repo-relative paths referenced via `//pkg:file` or `//:file` literals in `MODULE.bazel`
/// (and transitive `.MODULE.bazel` includes) via the unified policy layer.
pub fn extract_module_bazel_paths(workspace: &Path) -> HashSet<String> {
    discover_global_seeds(workspace).module_ref_paths
}

/// If `rel_path` is a `BUILD` or `BUILD.bazel` file, returns its Bazel package path
/// (`""` for the root package, `"a/b"` for `"a/b/BUILD.bazel"`).
pub fn build_file_package(rel_path: &str) -> Option<&str> {
    tcb::build_file_package(rel_path)
}

/// Runs `mq-impact` end-to-end: fast-paths pure barrier batches without spawning Bazel,
/// otherwise executes ONE `bazel query --output=streamed_proto` and analyzes all items in memory.
pub fn run_mq_impact(
    bazel_bin: &str,
    workspace: &Path,
    cfg: &MqImpactConfig,
    req: &ImpactRequest,
) -> Result<ImpactResponse> {
    if req.schema_version != 1 {
        bail!("unsupported impact schema_version {}", req.schema_version);
    }
    if req.changes.is_empty() {
        return Ok(ImpactResponse {
            schema_version: 1,
            results: BTreeMap::new(),
        });
    }

    // Reject duplicate item IDs so a later Scoped record can never overwrite an earlier Barrier.
    let mut seen_ids = HashSet::with_capacity(req.changes.len());
    for change in &req.changes {
        if !seen_ids.insert(change.id.as_str()) {
            bail!("duplicate item id `{}` in ImpactRequest", change.id);
        }
    }

    let seeds = discover_global_seeds(workspace);
    let mut results: BTreeMap<String, ItemImpact> = BTreeMap::new();
    let mut needs_graph: Vec<&ImpactChange> = Vec::new();

    // Fast path: classify obvious root-structural / MODULE.bazel-ref / invalid-input barriers
    // before spawning Bazel.
    for change in &req.changes {
        if let Some(barrier) = precheck_change_fast(
            change,
            &seeds.posix_paths,
            &cfg.barrier_paths,
            &seeds.module_ref_paths,
        ) {
            results.insert(change.id.clone(), barrier);
        } else {
            needs_graph.push(change);
        }
    }

    if needs_graph.is_empty() {
        return Ok(ImpactResponse {
            schema_version: 1,
            results,
        });
    }

    // When falling back to live Bazel query in a Git workspace, verify:
    // 1. Git state is not broken/unborn/bare (`Unavailable` -> fail closed!)
    // 2. Checked-out `HEAD` aligns with `req.base_sha` (`AX-GIT-07`)
    // 3. Working tree is clean and non-sparse (P0-07: live graph matches `base_sha`).
    let probe = crate::policy::probe_git_worktree(workspace);
    match &probe {
        crate::policy::WorktreeProbe::NotGit => {}
        crate::policy::WorktreeProbe::Unavailable(reason) => {
            for change in needs_graph {
                results.insert(
                    change.id.clone(),
                    ItemImpact::barrier_with(
                        BarrierClass::ErrorOrTimeout,
                        format!("Git workspace unavailable: {reason}"),
                    ),
                );
            }
            return Ok(ImpactResponse {
                schema_version: 1,
                results,
            });
        }
        crate::policy::WorktreeProbe::InsideWorkTree { .. } => {
            let (rev, _, _) = crate::policy::observe_git_revision_state_with_probe(
                workspace,
                &probe,
                (!req.base_sha.is_empty()).then_some(req.base_sha.as_str()),
                None,
            );
            let fail_reason = if rev.checkout_head_sha.is_none() {
                Some("workspace HEAD could not be resolved (unborn or corrupt Git HEAD)".to_string())
            } else if !rev.base_matches_checkout {
                Some(format!(
                    "workspace HEAD ({}) does not match requested base_sha ({})",
                    rev.checkout_head_sha.as_deref().unwrap_or(""),
                    rev.base_sha.as_deref().unwrap_or(&req.base_sha)
                ))
            } else if !rev.workspace_clean {
                Some(
                    "workspace is dirty, sparse, or has skip-worktree/assume-unchanged entries"
                        .to_string(),
                )
            } else {
                None
            };
            if let Some(reason) = fail_reason {
                for change in needs_graph {
                    results.insert(
                        change.id.clone(),
                        ItemImpact::barrier_with(BarrierClass::ErrorOrTimeout, reason.clone()),
                    );
                }
                return Ok(ImpactResponse {
                    schema_version: 1,
                    results,
                });
            }
        }
    }

    let query_expr = if cfg.query_expression.trim().is_empty() {
        "//...:*".to_string()
    } else {
        cfg.query_expression.clone()
    };
    let opts = BazelQueryOptions {
        bazel_bin: bazel_bin.to_string(),
        workspace_path: workspace.to_path_buf(),
        query_expression: query_expr,
        ..Default::default()
    };
    let graph = query_build_graph(&opts)?;
    let graph_results = analyze_changes_against_graph(&graph, workspace, cfg, &needs_graph);
    results.extend(graph_results);

    Ok(ImpactResponse {
        schema_version: 1,
        results,
    })
}

/// Pure in-memory analysis of a batch of changes against a pre-built `BuildGraph`.
pub fn analyze_changes_against_graph(
    graph: &BuildGraph,
    workspace: &Path,
    cfg: &MqImpactConfig,
    changes: &[&ImpactChange],
) -> BTreeMap<String, ItemImpact> {
    let seeds = discover_global_seeds(workspace);
    let idx = GraphImpactIndex::build(graph, cfg);

    let mut out = BTreeMap::new();
    for change in changes {
        let imp = analyze_single_change(
            graph,
            workspace,
            cfg,
            &seeds.posix_paths,
            &seeds.module_ref_paths,
            &idx,
            change,
        );
        out.insert(change.id.clone(), imp);
    }
    out
}

struct GraphImpactIndex {
    barrier_targets: FxHashSet<NodeId>,
    always_verify: BTreeSet<String>,
    ignore_affected: HashSet<String>,
    explicit_suite_tests: FxHashSet<NodeId>,
    pkg_rules: FxHashMap<String, Vec<NodeId>>,
}

impl GraphImpactIndex {
    fn build(graph: &BuildGraph, cfg: &MqImpactConfig) -> Self {
        let mut barrier_targets: FxHashSet<NodeId> = FxHashSet::default();
        let mut always_verify: BTreeSet<String> = BTreeSet::new();
        let mut ignore_affected: HashSet<String> = HashSet::new();
        let mut pkg_rules: FxHashMap<String, Vec<NodeId>> = FxHashMap::default();

        for (i, node) in graph.nodes.iter().enumerate() {
            if node.kind != TargetKind::Rule {
                continue;
            }
            let id = NodeId(i as u32);
            let label = graph.label_of(id);
            if graph.has_tag(id, "mq-barrier") {
                barrier_targets.insert(id);
            }
            if graph.has_tag(id, "mq-always-verify") {
                always_verify.insert(label.to_owned());
            }
            if graph.has_tag(id, "mq-ignore-affected") {
                ignore_affected.insert(label.to_owned());
            }
            if let Some(parsed) = parse_label(label) {
                if parsed.is_main_repo() {
                    pkg_rules
                        .entry(parsed.package.to_owned())
                        .or_default()
                        .push(id);
                }
            }
        }

        for t in &cfg.always_verify {
            let trimmed = t.trim();
            if !trimmed.is_empty() {
                always_verify.insert(trimmed.to_string());
            }
        }
        ignore_affected.extend(always_verify.iter().cloned());
        for t in &cfg.exclude_affected {
            let trimmed = t.trim();
            if !trimmed.is_empty() {
                ignore_affected.insert(trimmed.to_string());
            }
        }

        // Collect explicit non-wildcard universe terms (e.g. `//rbe:verify_matrix`) and
        // expand them through nested `test_suite` rules so their affected `manual` tests
        // are included without pulling in unrelated `manual` targets.
        let explicit_suites = extract_explicit_universe_suites(&cfg.universe);
        let explicit_suite_tests = graph.expand_suites(&explicit_suites);

        Self {
            barrier_targets,
            always_verify,
            ignore_affected,
            explicit_suite_tests,
            pkg_rules,
        }
    }
}

fn precheck_change_fast(
    change: &ImpactChange,
    extra_globals: &[String],
    extra_barrier_paths: &[String],
    module_files: &HashSet<String>,
) -> Option<ItemImpact> {
    let raw_fcs: Vec<(String, String)> = change
        .file_changes
        .iter()
        .map(|fc| (fc.status.clone(), fc.path.clone()))
        .collect();
    let (paths, changes) = match validate_mq_item_paths(&change.paths, &raw_fcs) {
        Ok(v) => v,
        Err(e) => return Some(ItemImpact::barrier_with(BarrierClass::ErrorOrTimeout, e.to_string())),
    };
    let path_iter = paths
        .iter()
        .map(|p| p.as_str())
        .chain(changes.iter().map(|c| c.path.as_str()));
    for p in path_iter {
        if let Some((class, reason)) =
            precheck_mq_path(p, extra_globals, extra_barrier_paths, module_files, |_| true)
        {
            return Some(ItemImpact::barrier_with(class, reason));
        }
    }
    None
}

fn analyze_single_change(
    graph: &BuildGraph,
    workspace: &Path,
    cfg: &MqImpactConfig,
    extra_globals: &[String],
    module_files: &HashSet<String>,
    idx: &GraphImpactIndex,
    change: &ImpactChange,
) -> ItemImpact {
    let raw_fcs: Vec<(String, String)> = change
        .file_changes
        .iter()
        .map(|fc| (fc.status.clone(), fc.path.clone()))
        .collect();
    let (canon_paths, canon_fcs) = match validate_mq_item_paths(&change.paths, &raw_fcs) {
        Ok(v) => v,
        Err(e) => return ItemImpact::barrier_with(BarrierClass::ErrorOrTimeout, e.to_string()),
    };
    let effective_paths: Vec<&str> = if !canon_paths.is_empty() {
        canon_paths.iter().map(|p| p.as_str()).collect()
    } else {
        canon_fcs.iter().map(|c| c.path.as_str()).collect()
    };

    if effective_paths.is_empty() {
        return classify_mq_item(
            None,
            false,
            std::iter::empty(),
            &BTreeSet::new(),
            &idx.always_verify,
            &idx.ignore_affected,
        );
    }

    // Explicit Added/Deleted/TypeChanged BUILD file alters package boundaries -> Structural
    // (matches TGR1 so corrupting TGR1 and falling back to query MQ never weakens conservatism).
    for ch in &canon_fcs {
        if tcb::is_build_file(ch.path.as_str()) && ch.kind != tcb::ChangeKind::Modified {
            return ItemImpact::barrier_with(
                BarrierClass::Structural,
                format!("package boundary BUILD {:?}: {}", ch.kind, ch.path.as_str()),
            );
        }
    }

    let known_pkg = |pkg: &str| idx.pkg_rules.get(pkg).is_some_and(|r| !r.is_empty());
    for &rel in &effective_paths {
        if let Some(hit) =
            precheck_mq_path(rel, extra_globals, &cfg.barrier_paths, module_files, known_pkg)
        {
            return ItemImpact::barrier_with(hit.0, hit.1);
        }
    }

    let mut seeds: Vec<NodeId> = Vec::new();
    let mut wildcards: BTreeSet<String> = BTreeSet::new();

    for &rel in &effective_paths {
        // Always seed exact source file AND any symlink nodes referencing `rel`.
        let src_nodes = graph.source_nodes_for_path(rel);
        let has_src_match = !src_nodes.is_empty();
        seeds.extend(src_nodes);

        // Case 1: Existing subpackage BUILD / BUILD.bazel edit.
        if let Some(pkg) = build_file_package(rel) {
            if let Some(rules) = idx.pkg_rules.get(pkg) {
                seeds.extend(rules.iter().copied());
                wildcards.insert(format!("//{pkg}:all"));
                continue;
            }
            return ItemImpact::barrier_with(
                BarrierClass::Structural,
                format!("new Bazel package added: {rel}"),
            );
        }

        // Case 2: Exact source file or symlink referent (including `.bzl` wired via `link_build_subincludes`).
        if has_src_match {
            continue;
        }

        // Case 3: `.bzl` file not present in `path_to_source_node`:
        // Fail closed to Structural unless explicitly `Added` and absent from disk at `base_sha`
        // (modified/deleted unindexed `.bzl` may be loaded by `MODULE.bazel` or outside `//...:*`).
        if rel.ends_with(".bzl") {
            let explicit_added_only = !canon_fcs.is_empty()
                && canon_fcs
                    .iter()
                    .filter(|c| c.path.as_str() == rel)
                    .all(|c| c.kind == tcb::ChangeKind::Added);
            if !explicit_added_only || workspace.join(rel).exists() {
                return ItemImpact::barrier_with(
                    BarrierClass::Structural,
                    format!("untracked Starlark extension changed: {rel}"),
                );
            }
        }

        // Case 4: Newly added or unreferenced file inside an existing non-root package.
        if let Some(pkg) = nearest_nonroot_pkg(workspace, rel, &idx.pkg_rules) {
            if let Some(rules) = idx.pkg_rules.get(&pkg) {
                seeds.extend(rules.iter().copied());
                continue;
            }
        }

        return ItemImpact::barrier_with(
            BarrierClass::Untracked,
            format!("path outside Bazel targets: {rel}"),
        );
    }

    if seeds.is_empty() && wildcards.is_empty() {
        return classify_mq_item(
            None,
            false,
            std::iter::empty(),
            &wildcards,
            &idx.always_verify,
            &idx.ignore_affected,
        );
    }

    seeds.sort_unstable();
    seeds.dedup();
    let rdeps = graph.reverse_deps(&seeds);

    let reached = rdeps.into_iter().filter_map(|id| {
        let node = &graph.nodes[id.0 as usize];
        if node.kind != TargetKind::Rule {
            return None;
        }
        let label = graph.label_of(id);
        let rc = graph.rule_class_of(id).unwrap_or("");
        Some(MqTargetMeta {
            label,
            rule_class: rc,
            is_test: tcb::is_test_rule_class(rc),
            is_manual: graph.has_tag(id, "manual"),
            is_suite: rc == "test_suite",
            is_mq_barrier: idx.barrier_targets.contains(&id),
            is_mq_always_verify: graph.has_tag(id, "mq-always-verify"),
            is_mq_ignore_affected: graph.has_tag(id, "mq-ignore-affected"),
            in_explicit_suite: idx.explicit_suite_tests.contains(&id),
        })
    });

    classify_mq_item(
        None,
        false,
        reached,
        &wildcards,
        &idx.always_verify,
        &idx.ignore_affected,
    )
}

fn nearest_nonroot_pkg(
    workspace: &Path,
    rel: &str,
    pkg_rules: &FxHashMap<String, Vec<NodeId>>,
) -> Option<String> {
    let mut cur = Path::new(rel).parent()?;
    while let Some(dir) = cur.to_str() {
        if dir.is_empty() || dir == "." {
            break;
        }
        let norm = crate::label::posix_path(dir).into_owned();
        if pkg_rules.contains_key(&norm) {
            return Some(norm);
        }
        let abs = workspace.join(dir);
        if abs.join("BUILD.bazel").is_file() || abs.join("BUILD").is_file() {
            return Some(norm);
        }
        cur = match cur.parent() {
            Some(p) => p,
            None => break,
        };
    }
    None
}

// Synthetic MQ precision & cross-engine regressions (including `new_file_in_crate_does_not_trigger_cargo_toml_mq_barrier`)
// are consolidated in `tests/nemesis_model.rs::named_precision_policy_and_migrated_regression_corpus`
// and `nemesis_mq_metamorphic_and_fallback_conservatism` across BuildGraph, SKR1, and TGR1.


/// Pre-observed Git worktree + revision state shared across all `mq-impact` reverse-index
/// candidates (eliminates redundant Git probes per candidate and overlaps cleanly with TGR1 load).
#[derive(Debug, Clone)]
pub struct PrecheckedMqGit {
    pub probe: crate::policy::WorktreeProbe,
    pub rev: Option<crate::policy::GitRevisionState>,
    pub base_obj: Option<crate::policy::VerifiedGitObject>,
}

impl PrecheckedMqGit {
    pub fn observe(workspace: &Path, base_sha: &str) -> Self {
        let probe = crate::policy::probe_git_worktree(workspace);
        match &probe {
            crate::policy::WorktreeProbe::InsideWorkTree { .. } => {
                let (rev, base_obj, _) = crate::policy::observe_git_revision_state_with_probe(
                    workspace,
                    &probe,
                    Some(base_sha),
                    None,
                );
                Self {
                    probe,
                    rev: Some(rev),
                    base_obj,
                }
            }
            _ => Self {
                probe,
                rev: None,
                base_obj: None,
            },
        }
    }

    pub fn workspace_scope(&self) -> crate::policy::WorkspaceScope {
        match &self.probe {
            crate::policy::WorktreeProbe::InsideWorkTree { scope, .. } => scope.clone(),
            crate::policy::WorktreeProbe::NotGit => crate::policy::WorkspaceScope::NotGit,
            crate::policy::WorktreeProbe::Unavailable(reason) => {
                crate::policy::WorkspaceScope::Invalid(reason.clone())
            }
        }
    }
}

pub fn evaluate_mq_batch_tgr1(
    idx: &Tgr1Index,
    workspace: &Path,
    base_sha: &str,
    cfg: &MqImpactConfig,
    changes: &[ImpactChange],
    expected_flags_hash: Option<&str>,
) -> Result<BTreeMap<String, ItemImpact>> {
    let git_ctx = PrecheckedMqGit::observe(workspace, base_sha);
    evaluate_mq_batch_tgr1_with_git(
        idx,
        workspace,
        base_sha,
        cfg,
        changes,
        expected_flags_hash,
        &git_ctx,
    )
}

pub fn evaluate_mq_batch_tgr1_with_git(
    idx: &Tgr1Index,
    workspace: &Path,
    base_sha: &str,
    cfg: &MqImpactConfig,
    changes: &[ImpactChange],
    expected_flags_hash: Option<&str>,
    git_ctx: &PrecheckedMqGit,
) -> Result<BTreeMap<String, ItemImpact>> {
    if (idx.feature_flags() & TGR1_FEAT_TARGET_META) == 0 {
        bail!("TGR1 index lacks FEAT_TARGET_META; falling back to Bazel for mq-impact");
    }
    if (idx.feature_flags() & TGR1_FEAT_WORKSPACE_COMPLETE) == 0 {
        bail!("TGR1 index lacks FEAT_WORKSPACE_COMPLETE; falling back to Bazel for mq-impact");
    }
    let mut seen_ids = HashSet::with_capacity(changes.len());
    for item in changes {
        if !seen_ids.insert(item.id.as_str()) {
            bail!("duplicate item id `{}` in mq-impact batch", item.id);
        }
    }

    if idx.baseline_sha().is_empty()
        || base_sha.is_empty()
        || idx.baseline_sha() == "HEAD"
        || base_sha == "HEAD"
    {
        bail!("unauthenticated baseline_sha or base_sha for TGR1 mq-impact");
    }

    // AX-GIT-07 & P0-06/P0-07: Distinguish genuine non-Git directories from broken/unborn Git
    // repos; inside a Git worktree require verified HEAD alignment AND clean non-sparse tree
    // BEFORE reading workspace seeds or `workspace.join(norm).exists()` (reusing `git_ctx`!).
    let (eval_base_sha, canon_drift) = match &git_ctx.probe {
        crate::policy::WorktreeProbe::Unavailable(reason) => {
            bail!("Git workspace unavailable for TGR1 mq-impact: {reason}");
        }
        crate::policy::WorktreeProbe::InsideWorkTree { .. } => {
            let Some(rev) = git_ctx.rev.as_ref() else {
                bail!("missing Git revision observation for worktree");
            };
            let Some(head_sha) = rev.checkout_head_sha.as_deref() else {
                bail!("workspace HEAD could not be resolved (unborn or corrupt Git HEAD)");
            };
            if !rev.base_matches_checkout {
                bail!(
                    "workspace HEAD ({head_sha}) does not match requested base_sha ({})",
                    rev.base_sha.as_deref().unwrap_or(base_sha)
                );
            }
            if !rev.workspace_clean {
                bail!("workspace is dirty, sparse, or has skip-worktree/assume-unchanged entries");
            }
            // Use the ALREADY-VERIFIED frozen base object observed above (0 extra spawns on exact hit!).
            let base_obj = git_ctx
                .base_obj
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("requested base_sha `{base_sha}` could not be resolved"))?;
            match crate::policy::resolve_baseline_match_against(workspace, idx.baseline_sha(), &base_obj)
            {
                crate::policy::BaselineMatch::Exact { eval_base_sha } => {
                    (eval_base_sha, Vec::new())
                }
                crate::policy::BaselineMatch::Stale {
                    stored_oid,
                    target_oid,
                } => {
                    let (raw_drift, gitlinks) = crate::git::git_name_status_with_gitlinks(
                        workspace,
                        &stored_oid,
                        Some(&target_oid),
                    )
                    .with_context(|| {
                        format!(
                            "failed to compute drift {stored_oid}..{target_oid}; refusing stale TGR1"
                        )
                    })?;
                    if !gitlinks.is_empty() {
                        bail!(
                            "submodule gitlink drift in {stored_oid}..{target_oid}: {:?}",
                            gitlinks
                        );
                    }
                    (target_oid, crate::git::canonicalize_file_changes(&raw_drift)?)
                }
                crate::policy::BaselineMatch::Unavailable(reason) => {
                    bail!("TGR1 baseline identity unavailable: {reason}");
                }
            }
        }
        crate::policy::WorktreeProbe::NotGit => {
            if idx.baseline_sha() != base_sha {
                bail!(
                    "stale TGR1 ({} != {base_sha}) cannot compute Git drift outside a Git repository",
                    idx.baseline_sha()
                );
            }
            (base_sha.to_string(), Vec::new())
        }
    };

    let explicit_suites = extract_explicit_universe_suites(&cfg.universe);
    for suite in &explicit_suites {
        if !idx.has_suite(suite) {
            bail!("requested universe suite {suite} is not indexed in TGR1");
        }
    }
    let suite_members = idx.expand_suites(&explicit_suites);
    let pr_flags = expected_flags_hash.unwrap_or("");
    let no_lock = LockChange::Unchanged;
    let has_file_deps = (idx.feature_flags() & TGR1_FEAT_FILE_DEPS) != 0;

    // Every check that can reject this index is above, so a fallback does not pay for this work.
    let seeds = discover_global_seeds(workspace);
    let module_paths = &seeds.module_ref_paths;
    let extra_globals = &seeds.posix_paths;

    let always_verify: BTreeSet<String> = idx
        .targets()
        .iter()
        .filter(|t| (t.flags & TGR1_TARGET_IS_MQ_ALWAYS_VERIFY) != 0)
        .map(|t| t.label.clone())
        .chain(cfg.always_verify.iter().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()))
        .collect();
    let ignore_affected: HashSet<String> = idx
        .targets()
        .iter()
        .filter(|t| (t.flags & TGR1_TARGET_IS_MQ_IGNORE_AFFECTED) != 0)
        .map(|t| t.label.clone())
        .chain(always_verify.iter().cloned())
        .chain(cfg.exclude_affected.iter().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()))
        .collect();

    let mut results = BTreeMap::new();
    for item in changes {
        let raw_fcs: Vec<(String, String)> = item
            .file_changes
            .iter()
            .map(|fc| (fc.status.clone(), fc.path.clone()))
            .collect();
        let (canon_paths, explicit_fcs) = match crate::tcb::validate_mq_item_paths(&item.paths, &raw_fcs) {
            Ok(pair) => pair,
            Err(err) => {
                results.insert(
                    item.id.clone(),
                    ItemImpact::barrier_with(BarrierClass::ErrorOrTimeout, err.to_string()),
                );
                continue;
            }
        };
        let all_paths: Vec<&str> = if !explicit_fcs.is_empty() {
            explicit_fcs.iter().map(|c| c.path.as_str()).collect()
        } else {
            canon_paths.iter().map(CanonicalPath::as_str).collect()
        };
        if all_paths.is_empty() {
            results.insert(
                item.id.clone(),
                ItemImpact {
                    mode: ImpactMode::Scoped,
                    barrier_class: BarrierClass::None,
                    reason: None,
                    affected: Vec::new(),
                    verify: always_verify.iter().cloned().collect(),
                },
            );
            continue;
        }

        let known_pkg = |pkg: &str| idx.pkg_id(pkg).is_some();
        let mut precheck_hit = None;
        for &norm in &all_paths {
            if let Some(hit) =
                crate::tcb::precheck_mq_path(norm, extra_globals, &cfg.barrier_paths, module_paths, known_pkg)
            {
                precheck_hit = Some(hit);
                break;
            }
            if tcb::is_bzl_file(norm)
                && (!has_file_deps
                    || idx
                        .file_dep_paths()
                        .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                        .is_err())
            {
                precheck_hit = Some((
                    BarrierClass::Structural,
                    format!("unindexed or uncovered .bzl changed: {norm}"),
                ));
                break;
            }
            if !tcb::is_build_file(norm)
                && !tcb::is_bzl_file(norm)
                && idx
                    .file_paths()
                    .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                    .is_err()
                && idx
                    .file_dep_paths()
                    .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                    .is_err()
            {
                let in_nonroot_pkg = idx
                    .containing_pkg_id(norm)
                    .is_some_and(|pid| !idx.packages()[pid as usize].is_empty());
                if !in_nonroot_pkg {
                    precheck_hit = Some((
                        BarrierClass::Untracked,
                        format!("path outside Bazel targets: {norm}"),
                    ));
                    break;
                }
            }
        }
        // Explicit Added/Deleted/TypeChanged BUILD file alters package boundaries -> Structural!
        if precheck_hit.is_none() {
            for ch in &explicit_fcs {
                if tcb::is_build_file(ch.path.as_str()) && ch.kind != ChangeKind::Modified {
                    precheck_hit = Some((
                        BarrierClass::Structural,
                        format!("package boundary BUILD {:?}: {}", ch.kind, ch.path.as_str()),
                    ));
                    break;
                }
            }
        }
        if let Some((class, reason)) = precheck_hit {
            results.insert(item.id.clone(), ItemImpact::barrier_with(class, reason));
            continue;
        }

        let file_changes: Vec<CanonicalChange> = if !explicit_fcs.is_empty() {
            explicit_fcs
        } else {
            let mut fcs = Vec::with_capacity(canon_paths.len());
            for cp in &canon_paths {
                let norm = cp.as_str();
                let in_index = idx
                    .file_paths()
                    .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                    .is_ok()
                    || idx
                        .file_dep_paths()
                        .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                        .is_ok();
                let exists_at_base = workspace.join(norm).exists();
                if !in_index {
                    fcs.push(CanonicalChange {
                        kind: ChangeKind::Added,
                        path: cp.clone(),
                    });
                } else if !exists_at_base {
                    fcs.push(CanonicalChange {
                        kind: ChangeKind::Deleted,
                        path: cp.clone(),
                    });
                } else {
                    fcs.push(CanonicalChange {
                        kind: ChangeKind::Modified,
                        path: cp.clone(),
                    });
                    if idx.is_in_listed_dir(norm) {
                        fcs.push(CanonicalChange {
                            kind: ChangeKind::Deleted,
                            path: cp.clone(),
                        });
                    }
                }
            }
            fcs
        };

        let req = Tgr1EvalRequest {
            base_sha: &eval_base_sha,
            pr_flags_hash: pr_flags,
            require_flags_match: expected_flags_hash.is_some(),
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&canon_drift),
            pr_changes: &file_changes,
            lock: &no_lock,
            extra_full_globs: extra_globals,
            include_suites: &explicit_suites,
            needs_exact_patterns: false,
            base_sha_mq_mode: true,
        };

        match idx.eval_raw(&req) {
            Skr1RawOutcome::Fallback(reason) => {
                bail!("TGR1 fallback for item {}: {reason}", item.id);
            }
            Skr1RawOutcome::Resolved {
                raw_target_ids,
                wildcards,
                full_rebuild,
                ..
            } => {
                let reached = raw_target_ids.into_iter().map(|tid| {
                    let t = &idx.targets()[tid as usize];
                    let is_suite = (t.flags & TGR1_TARGET_IS_TEST_SUITE) != 0
                        || t.rule_class == "test_suite";
                    MqTargetMeta {
                        label: &t.label,
                        rule_class: &t.rule_class,
                        is_test: (t.flags & TGR1_TARGET_IS_TEST) != 0,
                        is_manual: (t.flags & TGR1_TARGET_IS_MANUAL) != 0,
                        is_suite,
                        is_mq_barrier: (t.flags & TGR1_TARGET_IS_MQ_BARRIER) != 0,
                        is_mq_always_verify: (t.flags & TGR1_TARGET_IS_MQ_ALWAYS_VERIFY) != 0,
                        is_mq_ignore_affected: (t.flags & TGR1_TARGET_IS_MQ_IGNORE_AFFECTED) != 0,
                        in_explicit_suite: suite_members.contains(&tid),
                    }
                });
                let impact = crate::tcb::classify_mq_item(
                    None,
                    full_rebuild,
                    reached,
                    &wildcards,
                    &always_verify,
                    &ignore_affected,
                );
                results.insert(item.id.clone(), impact);
            }
        }
    }
    Ok(results)
}

/// Runs `git -c core.quotePath=false diff --raw --no-renames --relative -z <base>..<head>`
/// (or `<base>` vs working tree + untracked files if `head` is empty) and strictly parses every
/// mode, status byte, and UTF-8 path (R2-#10: rejects unknown statuses, truncated records, and
/// non-UTF8; P0.6: upgrades symlink `120000` modifications to `TypeChanged` so stale-drift
/// widening fails closed when symlink targets change).

impl crate::baseline::ReverseIndex {
    pub fn evaluate_mq_batch(
        &self,
        workspace: &Path,
        base_sha: &str,
        cfg: &MqImpactConfig,
        changes: &[ImpactChange],
        expected_flags_hash: Option<&str>,
    ) -> Result<BTreeMap<String, ItemImpact>> {
        evaluate_mq_batch_tgr1(
            &self.index,
            workspace,
            base_sha,
            cfg,
            changes,
            expected_flags_hash,
        )
    }
}

impl crate::skr1::Skr1Index {
    /// Evaluates a `git-mq` batch by converting this legacy `SKR1` index into `TGR1` and
    /// running the single `Tgr1Index` evaluation engine (`evaluate_mq_batch_tgr1`).
    pub fn evaluate_mq_batch(
        &self,
        workspace: &Path,
        base_sha: &str,
        cfg: &MqImpactConfig,
        changes: &[ImpactChange],
        expected_flags_hash: Option<&str>,
    ) -> Result<BTreeMap<String, ItemImpact>> {
        evaluate_mq_batch_tgr1(
            &crate::tgr1::Tgr1Index::from_skr1(self),
            workspace,
            base_sha,
            cfg,
            changes,
            expected_flags_hash,
        )
    }
}
