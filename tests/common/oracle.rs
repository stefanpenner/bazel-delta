//! Independent declarative fixed-point truth & MQ policy oracle for `bazel-delta`.
//!
//! Deliberately avoids calling production `eval_skr1_raw`, `Tgr1Index::eval_raw`,
//! production `Csr`, or `tcb::classify_mq_item` so model truth is genuinely independent.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

use bazel_delta::aquery::{IndexedAction, InvertedActionIndex};
use bazel_delta::glob::matches_glob;
use bazel_delta::graph::BuildGraph;
use bazel_delta::mq_impact::MqImpactConfig;
use bazel_delta::proto::{Attribute, Rule, SourceFile, Target, target_type};
use bazel_delta::skr1::{
    Csr, FEAT_DECLARED_OVERLAY, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_LISTING_DEPS,
    FEAT_TARGET_META, FEAT_WORKSPACE_COMPLETE, Skr1Index,
};
use bazel_delta::tcb::{CanonicalChange, ChangeKind, LockChange};
use bazel_delta::tgr1::Tgr1Index;

/// Naive reference reverse-dependency BFS closure (zero optimization, pure ground truth).
pub fn oracle_reverse_closure(
    num_nodes: usize,
    edges: &[(usize, usize)],
    seeds: &[usize],
) -> BTreeSet<usize> {
    let mut rev = vec![Vec::new(); num_nodes];
    for &(from, to) in edges {
        rev[to].push(from);
    }
    let mut visited = BTreeSet::new();
    let mut q = VecDeque::new();
    for &s in seeds {
        if visited.insert(s) {
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &p in &rev[u] {
            if visited.insert(p) {
                q.push_back(p);
            }
        }
    }
    visited
}

#[derive(Debug, Clone)]
pub struct ModelTarget {
    pub label: String,
    pub pkg: String,
    pub rule_class: String,
    pub is_test: bool,
    pub is_manual: bool,
    pub is_suite: bool,
    pub is_mq_barrier: bool,
    pub is_mq_always_verify: bool,
    pub is_mq_ignore_affected: bool,
    pub is_external: bool,
    pub ext_repo: Option<String>,
    pub zero_action_forwarding: bool,
    /// Direct rule-level target dependencies (indices into `ModelWorld::targets`).
    pub dep_targets: Vec<usize>,
    /// Direct source files declared on the rule (used for forwarding rules / query graph).
    pub direct_srcs: Vec<String>,
    /// Direct member target IDs if `is_suite == true`.
    pub suite_members: Vec<usize>,
    /// Directories globbed by this target (obeys Bazel subpackage boundaries).
    pub glob_dirs: Vec<String>,
    /// `.bzl` files loaded by this target's package.
    pub loaded_bzl: Vec<String>,
    /// C++ `-I`/`-iquote` include roots (crosses Bazel subpackage boundaries!).
    pub include_roots: Vec<String>,
}

impl ModelTarget {
    pub fn main_rule(label: &str, pkg: &str, rule_class: &str) -> Self {
        let is_test = rule_class.ends_with("_test");
        let is_suite = rule_class == "test_suite";
        Self {
            label: label.to_string(),
            pkg: pkg.to_string(),
            rule_class: rule_class.to_string(),
            is_test,
            is_manual: false,
            is_suite,
            is_mq_barrier: false,
            is_mq_always_verify: false,
            is_mq_ignore_affected: false,
            is_external: false,
            ext_repo: None,
            zero_action_forwarding: false,
            dep_targets: Vec::new(),
            direct_srcs: Vec::new(),
            suite_members: Vec::new(),
            glob_dirs: Vec::new(),
            loaded_bzl: Vec::new(),
            include_roots: Vec::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct ModelAction {
    pub owner_tid: usize,
    pub mnemonic: String,
    pub discovers_inputs: bool,
    pub is_no_cache: bool,
    /// Inputs discovered by Bazel at baseline indexing time.
    pub baseline_discovered_inputs: BTreeSet<String>,
    /// Extra declared inputs (pruned at baseline, potentially activated by drift!).
    pub declared_extra_inputs: BTreeSet<String>,
    /// Ground-truth actual inputs used at PR evaluation time (after any drift!).
    pub actual_inputs: BTreeSet<String>,
    /// TreeArtifact input directory paths (`declare_directory`).
    pub tree_input_dirs: Vec<String>,
    /// Pruned TreeArtifact input directory paths (declared extra, activated under drift).
    pub pruned_tree_dirs: Vec<String>,
    /// Output artifact paths produced by this action.
    pub outputs: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ModelWorld {
    pub baseline_sha: String,
    pub base_sha: String,
    pub flags_hash: String,
    pub packages: BTreeSet<String>,
    pub targets: Vec<ModelTarget>,
    pub actions: Vec<ModelAction>,
    /// Symlinks in workspace: `link_path -> referent_path`.
    pub symlinks: BTreeMap<String, String>,
    /// Paths that exist on disk at `base_sha`.
    pub existing_files: BTreeSet<String>,
    /// `MODULE.bazel` referenced files.
    pub module_ref_files: HashSet<String>,
}

impl ModelWorld {
    pub fn containing_pkg(&self, path: &str) -> Option<String> {
        let mut cur = path;
        loop {
            let dir = cur.rsplit_once('/').map_or("", |(d, _)| d);
            if self.packages.contains(dir) {
                return Some(dir.to_string());
            }
            if dir.is_empty() {
                return None;
            }
            cur = dir;
        }
    }

    pub fn nearest_strict_ancestor_pkg(&self, pkg: &str) -> Option<String> {
        if pkg.is_empty() {
            return None;
        }
        let mut cur = pkg;
        loop {
            let parent = cur.rsplit_once('/').map_or("", |(d, _)| d);
            if self.packages.contains(parent) {
                return Some(parent.to_string());
            }
            if parent.is_empty() {
                return None;
            }
            cur = parent;
        }
    }
}

/// Fault switches applied when materializing production `SKR1` / `TGR1` indexes from `ModelWorld`.
#[derive(Debug, Clone, Default)]
pub struct IndexBuildFaults {
    /// Populate SKR1 `listing_dir_*` from `glob_dirs` (native aquery builder leaves this off!).
    pub populate_listing_deps: bool,
    /// Include declared overlay on all discovering actions (unless excluded by `drop_overlay_action`).
    pub include_declared_overlay: bool,
    /// Drop declared overlay for a single specific action index (A27 partial overlay fault!).
    pub drop_overlay_action: Option<usize>,
    /// Strip `FEAT_TARGET_META`.
    pub drop_target_meta: bool,
    /// Strip `FEAT_WORKSPACE_COMPLETE`.
    pub drop_workspace_complete: bool,
    /// Strip `FEAT_FILE_DEPS`.
    pub drop_file_deps: bool,
    /// Strip `FEAT_INCLUDE_ROOTS`.
    pub drop_include_roots: bool,
    /// Override `baseline_sha` (e.g. `""` or `"HEAD"`).
    pub override_baseline_sha: Option<String>,
    /// Override `flags_hash`.
    pub override_flags_hash: Option<String>,
}

/// Independent ground-truth evaluation result.
#[derive(Debug, Clone)]
pub struct OracleTruth {
    pub full_rebuild: bool,
    pub required_raw_main_labels: BTreeSet<String>,
    pub required_barrier: bool,
}

fn independent_build_pkg(path: &str) -> Option<&str> {
    if path == "BUILD" || path == "BUILD.bazel" {
        Some("")
    } else {
        path.strip_suffix("/BUILD.bazel")
            .or_else(|| path.strip_suffix("/BUILD"))
    }
}

fn independent_is_root_global(path: &str, extra_globs: &[String]) -> bool {
    if path == "MODULE.bazel.lock" {
        return false;
    }
    let builtin = matches!(
        path,
        "MODULE.bazel"
            | "REPO.bazel"
            | "WORKSPACE"
            | "WORKSPACE.bazel"
            | "WORKSPACE.bzlmod"
            | ".bazelrc"
            | ".bazelversion"
            | ".bazeliskrc"
            | ".bazelignore"
            | "tools/bazel"
    ) || (!path.contains('/')
        && (path.starts_with(".bazelrc.") || path.starts_with("MODULE.bazel.")))
        || path.ends_with(".bazelrc");
    builtin
        || extra_globs
            .iter()
            .map(|g| g.trim())
            .filter(|g| !g.is_empty())
            .any(|g| matches_glob(g, path))
}

fn independent_ext_match(canonical: &str, changed: &str) -> bool {
    if canonical.is_empty() || changed.is_empty() {
        return false;
    }
    canonical == changed
        || canonical
            .split(['+', '~'])
            .next()
            .is_some_and(|b| b == changed)
        || canonical
            .strip_suffix(changed)
            .is_some_and(|p| p.ends_with('+') || p.ends_with('~'))
}

fn path_inside_dir(path: &str, dir: &str) -> bool {
    if dir.is_empty() {
        true
    } else {
        path == dir
            || (path.starts_with(dir) && path.as_bytes().get(dir.len()) == Some(&b'/'))
    }
}

/// Computes the independent fixed-point ground-truth set of impacted targets for `world`.
pub fn oracle_truth(
    world: &ModelWorld,
    changes: &[CanonicalChange],
    lock: &LockChange,
    extra_full_globs: &[String],
) -> OracleTruth {
    if changes
        .iter()
        .any(|c| independent_is_root_global(c.path.as_str(), extra_full_globs))
    {
        let all_main: BTreeSet<String> = world
            .targets
            .iter()
            .filter(|t| !t.is_external)
            .map(|t| t.label.clone())
            .collect();
        let req_barrier = world.targets.iter().any(|t| !t.is_external && t.is_mq_barrier);
        return OracleTruth {
            full_rebuild: true,
            required_raw_main_labels: all_main,
            required_barrier: req_barrier,
        };
    }

    // 1. Seed affected artifact paths (including symlink aliases whose referent changed!).
    let mut dirty_paths: BTreeSet<String> = BTreeSet::new();
    let mut dirty_tids: BTreeSet<usize> = BTreeSet::new();

    for ch in changes {
        let p = ch.path.as_str();
        dirty_paths.insert(p.to_string());
        for (link, referent) in &world.symlinks {
            if path_inside_dir(p, referent) {
                dirty_paths.insert(link.clone());
            }
        }

        // BUILD file edit / boundary change
        if let Some(pkg) = independent_build_pkg(p) {
            for (tid, t) in world.targets.iter().enumerate() {
                if !t.is_external && t.pkg == pkg {
                    dirty_tids.insert(tid);
                }
            }
            if ch.kind != ChangeKind::Modified
                && let Some(anc) = world.nearest_strict_ancestor_pkg(pkg)
            {
                for (tid, t) in world.targets.iter().enumerate() {
                    if !t.is_external && t.pkg == anc {
                        dirty_tids.insert(tid);
                    }
                }
            }
        }

        // `.bzl` file edit
        if p.ends_with(".bzl") {
            let mut matched_any = false;
            for (tid, t) in world.targets.iter().enumerate() {
                if t.loaded_bzl.iter().any(|b| b == p) {
                    dirty_tids.insert(tid);
                    matched_any = true;
                }
            }
            if !matched_any && ch.kind != ChangeKind::Added {
                // Unindexed .bzl modified -> conservatively all main targets!
                let all_main: BTreeSet<String> = world
                    .targets
                    .iter()
                    .filter(|t| !t.is_external)
                    .map(|t| t.label.clone())
                    .collect();
                let req_barrier = world.targets.iter().any(|t| !t.is_external && t.is_mq_barrier);
                return OracleTruth {
                    full_rebuild: true,
                    required_raw_main_labels: all_main,
                    required_barrier: req_barrier,
                };
            }
        }

        // Non-modify edits: glob() dirs (stopping at subpackage boundary) + C++ include roots
        if ch.kind != ChangeKind::Modified {
            let containing = world.containing_pkg(p);
            for (tid, t) in world.targets.iter().enumerate() {
                // Glob respects Bazel subpackage boundary: only targets in `containing` pkg match.
                if containing.as_deref() == Some(t.pkg.as_str())
                    && t.glob_dirs.iter().any(|d| path_inside_dir(p, d))
                {
                    dirty_tids.insert(tid);
                }
                // Include roots cross package boundaries!
                if t.include_roots.iter().any(|r| path_inside_dir(p, r)) {
                    dirty_tids.insert(tid);
                }
            }
        }
    }

    // Lockfile external repos
    match lock {
        LockChange::Global => {
            let all_main: BTreeSet<String> = world
                .targets
                .iter()
                .filter(|t| !t.is_external)
                .map(|t| t.label.clone())
                .collect();
            let req_barrier = world.targets.iter().any(|t| !t.is_external && t.is_mq_barrier);
            return OracleTruth {
                full_rebuild: true,
                required_raw_main_labels: all_main,
                required_barrier: req_barrier,
            };
        }
        LockChange::ChangedExact(repos) => {
            for r in repos {
                let mut hit = false;
                for (tid, t) in world.targets.iter().enumerate() {
                    if t.ext_repo
                        .as_deref()
                        .is_some_and(|er| independent_ext_match(er, r))
                    {
                        dirty_tids.insert(tid);
                        hit = true;
                    }
                }
                if !hit {
                    // Unmatched external repo -> Starlark-only / global
                    let all_main: BTreeSet<String> = world
                        .targets
                        .iter()
                        .filter(|t| !t.is_external)
                        .map(|t| t.label.clone())
                        .collect();
                    let req_barrier = world.targets.iter().any(|t| !t.is_external && t.is_mq_barrier);
                    return OracleTruth {
                        full_rebuild: true,
                        required_raw_main_labels: all_main,
                        required_barrier: req_barrier,
                    };
                }
            }
        }
        LockChange::Unchanged => {}
    }

    // 2. Fixed-point closure over actions, forwarding/zero-action rules, target deps, and suites!
    loop {
        let prev_tids = dirty_tids.len();
        let prev_paths = dirty_paths.len();

        // Direct source files on zero-action forwarding / barrier rules
        for (tid, t) in world.targets.iter().enumerate() {
            if t.direct_srcs.iter().any(|s| dirty_paths.contains(s)) {
                dirty_tids.insert(tid);
            }
        }

        // Actions: check actual_inputs + tree dirs -> mark owner + emit outputs
        for act in &world.actions {
            let hit_file = act.actual_inputs.iter().any(|inp| dirty_paths.contains(inp));
            let hit_tree = act
                .tree_input_dirs
                .iter()
                .any(|dir| dirty_paths.iter().any(|dp| path_inside_dir(dp, dir)));
            if hit_file || hit_tree || dirty_tids.contains(&act.owner_tid) {
                dirty_tids.insert(act.owner_tid);
                for out in &act.outputs {
                    dirty_paths.insert(out.clone());
                }
            }
        }

        // Forwarding / target-level dependency propagation:
        // If `t` depends on a dirty target `d` that is zero-action forwarding (or external, or suite),
        // or if `t` is a build_test/suite over `d`, `t` becomes dirty!
        for (tid, t) in world.targets.iter().enumerate() {
            if t.dep_targets.iter().any(|d| {
                dirty_tids.contains(d)
                    && (world.targets[*d].zero_action_forwarding
                        || world.targets[*d].is_external
                        || t.zero_action_forwarding
                        || t.rule_class == "build_test")
            }) {
                dirty_tids.insert(tid);
            }
            if t.is_suite && t.suite_members.iter().any(|m| dirty_tids.contains(m)) {
                dirty_tids.insert(tid);
            }
        }

        if dirty_tids.len() == prev_tids && dirty_paths.len() == prev_paths {
            break;
        }
    }

    let required_raw_main_labels: BTreeSet<String> = dirty_tids
        .iter()
        .filter_map(|&tid| {
            let t = &world.targets[tid];
            (!t.is_external).then(|| t.label.clone())
        })
        .collect();
    let required_barrier = dirty_tids
        .iter()
        .any(|&tid| !world.targets[tid].is_external && world.targets[tid].is_mq_barrier);

    OracleTruth {
        full_rebuild: false,
        required_raw_main_labels,
        required_barrier,
    }
}

/// Independently expands Bazel patterns (`//...`, `//pkg:all`, concrete labels) using true Bazel
/// `manual` exclusion semantics (never calling production filter code!).
pub fn expand_bazel_patterns(
    world: &ModelWorld,
    concrete: &BTreeSet<String>,
    wildcards: &BTreeSet<String>,
    include_manual: bool,
    explicit_suites: &[String],
) -> BTreeSet<String> {
    let suite_members = expand_model_suites(world, explicit_suites);
    let mut out = BTreeSet::new();

    for c in concrete {
        if c == "//..." {
            for t in &world.targets {
                if !t.is_external && !t.is_manual {
                    out.insert(t.label.clone());
                }
            }
        } else if let Some(pkg) = c.strip_prefix("//").and_then(|s| s.strip_suffix(":all")) {
            for t in &world.targets {
                if !t.is_external && t.pkg == pkg && !t.is_manual {
                    out.insert(t.label.clone());
                }
            }
        } else if let Some(t) = world.targets.iter().find(|t| &t.label == c && !t.is_external) {
            if t.is_suite {
                // Real Bazel `bazel test //pkg:suite` expands explicit test_suite labels to members!
                for m in expand_model_suites(world, std::slice::from_ref(c)) {
                    out.insert(m);
                }
            } else if include_manual || !t.is_manual || suite_members.contains(&t.label) {
                out.insert(t.label.clone());
            }
        }
    }
    for w in wildcards {
        if w == "//..." {
            for t in &world.targets {
                if !t.is_external && !t.is_manual {
                    out.insert(t.label.clone());
                }
            }
        } else if let Some(pkg) = w.strip_prefix("//").and_then(|s| s.strip_suffix(":all")) {
            for t in &world.targets {
                if !t.is_external && t.pkg == pkg && !t.is_manual {
                    out.insert(t.label.clone());
                }
            }
        }
    }
    out
}

pub fn expand_model_suites(world: &ModelWorld, suites: &[String]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut q = VecDeque::new();
    let mut seen = BTreeSet::new();
    for s in suites {
        if let Some(pos) = world.targets.iter().position(|t| &t.label == s) {
            q.push_back(pos);
        }
    }
    while let Some(cur) = q.pop_front() {
        if !seen.insert(cur) {
            continue;
        }
        for &m in &world.targets[cur].suite_members {
            if world.targets[m].is_suite {
                q.push_back(m);
            } else {
                out.insert(world.targets[m].label.clone());
            }
        }
    }
    out
}

/// Independent MQ policy oracle (separate from `tcb::classify_mq_item`).
#[derive(Debug, Clone)]
pub struct OracleMqExpected {
    pub must_be_barrier: bool,
    pub required_verify: BTreeSet<String>,
    pub required_affected: BTreeSet<String>,
}

pub fn oracle_mq_expected(
    world: &ModelWorld,
    changes: &[CanonicalChange],
    cfg: &MqImpactConfig,
    extra_globals: &[String],
) -> OracleMqExpected {
    // Structural / ModuleRef / non-modify BUILD / root BUILD barriers
    for ch in changes {
        let p = ch.path.as_str();
        if p == "MODULE.bazel.lock"
            || p == ".mq.toml"
            || independent_is_root_global(p, extra_globals)
            || cfg.barrier_paths.iter().any(|g| matches_glob(g, p))
            || world.module_ref_files.contains(p)
        {
            return OracleMqExpected {
                must_be_barrier: true,
                required_verify: BTreeSet::new(),
                required_affected: BTreeSet::new(),
            };
        }
        if let Some(pkg) = independent_build_pkg(p)
            && (pkg.is_empty() || !world.packages.contains(pkg) || ch.kind != ChangeKind::Modified)
        {
            return OracleMqExpected {
                must_be_barrier: true,
                required_verify: BTreeSet::new(),
                required_affected: BTreeSet::new(),
            };
        }
    }

    let truth = oracle_truth(world, changes, &LockChange::Unchanged, extra_globals);
    if truth.full_rebuild || truth.required_barrier {
        return OracleMqExpected {
            must_be_barrier: true,
            required_verify: BTreeSet::new(),
            required_affected: BTreeSet::new(),
        };
    }

    let explicit_suites: Vec<String> = cfg
        .universe
        .iter()
        .filter(|u| {
            u.starts_with("//")
                && !u.ends_with("/...")
                && !u.ends_with(":all")
                && !u.ends_with(":*")
        })
        .cloned()
        .collect();
    let suite_members = expand_model_suites(world, &explicit_suites);

    let mut always_verify: BTreeSet<String> = cfg.always_verify.iter().cloned().collect();
    let mut ignore_affected: HashSet<String> = cfg.exclude_affected.iter().cloned().collect();
    for t in &world.targets {
        if !t.is_external && t.is_mq_always_verify {
            always_verify.insert(t.label.clone());
        }
        if !t.is_external && (t.is_mq_ignore_affected || t.is_mq_always_verify) {
            ignore_affected.insert(t.label.clone());
        }
    }
    ignore_affected.extend(always_verify.iter().cloned());

    let mut required_affected = BTreeSet::new();
    let mut required_verify = always_verify;

    for lbl in &truth.required_raw_main_labels {
        let Some(t) = world.targets.iter().find(|t| &t.label == lbl) else {
            continue;
        };
        if t.is_suite {
            continue;
        }
        let ignored = ignore_affected.contains(lbl);
        if !ignored {
            required_affected.insert(lbl.clone());
            let buildable = !matches!(
                t.rule_class.as_str(),
                "" | "source file"
                    | "generated file"
                    | "filegroup"
                    | "test_suite"
                    | "alias"
                    | "config_setting"
                    | "package_group"
            ) && !t.rule_class.ends_with("_flag");
            if (t.is_test && (!t.is_manual || suite_members.contains(lbl)))
                || (!t.is_test && !t.is_manual && buildable)
            {
                required_verify.insert(lbl.clone());
            }
        }
    }

    OracleMqExpected {
        must_be_barrier: false,
        required_verify,
        required_affected,
    }
}

/// Materializes `ModelWorld` through the REAL production pipeline:
/// `BuildGraph` + `InvertedActionIndex` -> `Skr1Index::from_action_index` -> `Tgr1Index::from_skr1`!
pub fn materialize_production_indexes(
    world: &ModelWorld,
    faults: &IndexBuildFaults,
) -> (BuildGraph, InvertedActionIndex, Skr1Index, Tgr1Index) {
    // 1. Build real `BuildGraph` (rules, tags, BUILD subincludes, source files, symlinks).
    let mut g = BuildGraph::with_capacity(world.targets.len() * 2 + 16);

    // Collect per-package `.bzl` subincludes
    let mut pkg_bzls: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for t in &world.targets {
        if !t.is_external {
            let e = pkg_bzls.entry(t.pkg.as_str()).or_default();
            for b in &t.loaded_bzl {
                e.insert(b.as_str());
            }
        }
    }
    for pkg in &world.packages {
        let build_lbl = if pkg.is_empty() {
            "//:BUILD.bazel".to_string()
        } else {
            format!("//{pkg}:BUILD.bazel")
        };
        let subincludes: Vec<String> = pkg_bzls
            .get(pkg.as_str())
            .into_iter()
            .flat_map(|s| s.iter())
            .map(|b| path_to_label(world, b))
            .collect();
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some(build_lbl),
                    subinclude: subincludes,
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }

    // Collect all source files referenced by actions / direct_srcs / symlinks
    let mut all_src_paths: BTreeSet<String> = BTreeSet::new();
    for t in &world.targets {
        for s in &t.direct_srcs {
            all_src_paths.insert(s.clone());
        }
        for b in &t.loaded_bzl {
            all_src_paths.insert(b.clone());
        }
    }
    for a in &world.actions {
        for s in &a.baseline_discovered_inputs {
            if !s.starts_with("bazel-out/") {
                all_src_paths.insert(s.clone());
            }
        }
        for s in &a.declared_extra_inputs {
            if !s.starts_with("bazel-out/") {
                all_src_paths.insert(s.clone());
            }
        }
    }
    for (link, referent) in &world.symlinks {
        all_src_paths.insert(link.clone());
        all_src_paths.insert(referent.clone());
    }
    for sp in &all_src_paths {
        if independent_build_pkg(sp).is_some() {
            continue;
        }
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some(path_to_label(world, sp)),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }

    // Ingest every target rule (including direct action source inputs so BuildGraph mirrors `bazel query`)
    for (ti, t) in world.targets.iter().enumerate() {
        let mut rule_inputs: Vec<String> = Vec::new();
        for &dep_tid in &t.dep_targets {
            rule_inputs.push(world.targets[dep_tid].label.clone());
        }
        for &m_tid in &t.suite_members {
            rule_inputs.push(world.targets[m_tid].label.clone());
        }
        for s in &t.direct_srcs {
            rule_inputs.push(path_to_label(world, s));
        }
        for act in world.actions.iter().filter(|a| a.owner_tid == ti) {
            for s in &act.baseline_discovered_inputs {
                if !s.starts_with("bazel-out/") {
                    let lbl = path_to_label(world, s);
                    if !rule_inputs.contains(&lbl) {
                        rule_inputs.push(lbl);
                    }
                }
            }
        }
        if let Some(ref er) = t.ext_repo {
            rule_inputs.push(format!("@@{er}//:ext_dep"));
        }
        let mut tags = Vec::new();
        if t.is_manual {
            tags.push("manual".to_string());
        }
        if t.is_mq_barrier {
            tags.push("mq-barrier".to_string());
        }
        if t.is_mq_always_verify {
            tags.push("mq-always-verify".to_string());
        }
        if t.is_mq_ignore_affected {
            tags.push("mq-ignore-affected".to_string());
        }
        let mut attrs = vec![Attribute {
            name: Some("tags".into()),
            string_list_value: tags,
            ..Default::default()
        }];
        if t.is_suite {
            attrs.push(Attribute {
                name: Some("tests".into()),
                string_list_value: t
                    .suite_members
                    .iter()
                    .map(|&m| world.targets[m].label.clone())
                    .collect(),
                ..Default::default()
            });
        }
        let loc = if t.is_external {
            None
        } else if t.pkg.is_empty() {
            Some("BUILD.bazel:1:1".to_string())
        } else {
            Some(format!("{}/BUILD.bazel:1:1", t.pkg))
        };
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(t.label.clone()),
                    rule_class: Some(t.rule_class.clone()),
                    location: loc,
                    rule_input: rule_inputs,
                    attribute: attrs,
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }
    g.link_build_subincludes(None);
    // Wire symlink referent aliases directly into `BuildGraph`
    for (link, referent) in &world.symlinks {
        if let Some(&link_nid) = g.path_to_source_node.get(link) {
            g.symlink_referent_to_nodes
                .entry(referent.clone())
                .or_default()
                .push(link_nid);
        }
    }
    g.build_reverse_edges();

    // 2. Build real `InvertedActionIndex` from `world.actions`
    let mut aidx = InvertedActionIndex::default();
    aidx.index_sha = faults
        .override_baseline_sha
        .clone()
        .unwrap_or_else(|| world.baseline_sha.clone());
    aidx.flags_fingerprint = faults
        .override_flags_hash
        .clone()
        .unwrap_or_else(|| world.flags_hash.clone());
    aidx.includes_declared_inputs = faults.include_declared_overlay;
    for pkg in &world.packages {
        aidx.known_packages.insert(pkg.clone());
    }

    let mut path_to_art_id: BTreeMap<(String, bool), u32> = BTreeMap::new();
    let mut next_art_id = 1u32;
    let mut get_art = |aidx: &mut InvertedActionIndex, path: &str, is_tree: bool| -> u32 {
        let key = (path.to_string(), is_tree);
        if let Some(&id) = path_to_art_id.get(&key) {
            return id;
        }
        let id = next_art_id;
        next_art_id += 1;
        path_to_art_id.insert(key, id);
        aidx.artifact_paths.insert(id, path.to_string());
        aidx.path_to_artifacts
            .entry(path.to_string())
            .or_default()
            .push(id);
        if is_tree {
            aidx.tree_artifact_prefixes.push((path.to_string(), id));
        }
        id
    };

    let mut next_ds_id = 1u32;
    for (ai, act) in world.actions.iter().enumerate() {
        let owner = &world.targets[act.owner_tid];
        let mut active_art_ids = Vec::new();
        for inp in &act.baseline_discovered_inputs {
            active_art_ids.push(get_art(&mut aidx, inp, false));
        }
        for tree_dir in &act.tree_input_dirs {
            active_art_ids.push(get_art(&mut aidx, tree_dir, true));
        }
        if let Some(ref er) = owner.ext_repo {
            active_art_ids.push(get_art(&mut aidx, &format!("external/{er}/dep.txt"), false));
        }

        let active_ds = next_ds_id;
        next_ds_id += 1;
        for &aid in &active_art_ids {
            aidx.artifact_to_depsets
                .entry(aid)
                .or_default()
                .push(active_ds);
        }
        aidx.depset_to_actions
            .entry(active_ds)
            .or_default()
            .push(ai);

        let mut declared_extra_ds = Vec::new();
        let allow_overlay =
            faults.include_declared_overlay && faults.drop_overlay_action != Some(ai);
        if allow_overlay && (!act.declared_extra_inputs.is_empty() || !act.pruned_tree_dirs.is_empty())
        {
            let dec_ds = next_ds_id;
            next_ds_id += 1;
            for inp in &act.declared_extra_inputs {
                let aid = get_art(&mut aidx, inp, false);
                aidx.artifact_to_depsets
                    .entry(aid)
                    .or_default()
                    .push(dec_ds);
            }
            for ptree in &act.pruned_tree_dirs {
                let aid = get_art(&mut aidx, ptree, true);
                aidx.artifact_to_depsets
                    .entry(aid)
                    .or_default()
                    .push(dec_ds);
            }
            aidx.declared_depset_to_actions
                .entry(dec_ds)
                .or_default()
                .push(ai);
            declared_extra_ds.push(dec_ds);
        }

        let mut out_ids = Vec::new();
        for outp in &act.outputs {
            out_ids.push(get_art(&mut aidx, outp, false));
        }
        let primary_output = act
            .outputs
            .first()
            .cloned()
            .unwrap_or_else(|| format!("bazel-out/k8/bin/{ai}.out"));

        aidx.actions.push(IndexedAction {
            target_label: owner.label.clone(),
            mnemonic: act.mnemonic.clone(),
            action_key: format!("ak_{ai}"),
            discovers_inputs: act.discovers_inputs,
            is_no_cache: act.is_no_cache,
            primary_output_path: primary_output,
            input_dep_set_ids: vec![active_ds],
            declared_extra_dep_set_ids: declared_extra_ds,
            output_artifact_ids: out_ids,
        });
    }

    // 3. Call the REAL production `Skr1Index::from_action_index`!
    let mut skr1 = Skr1Index::from_action_index(&aidx, Some(&g));
    skr1.feature_flags |= FEAT_WORKSPACE_COMPLETE;

    // Populate include_roots from `world.targets` (merges with any inferred include roots).
    let mut inc_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    for (i, dir) in skr1.include_root_dirs.iter().enumerate() {
        inc_map
            .entry(dir.clone())
            .or_default()
            .extend(skr1.include_root_targets.neighbors(i));
    }
    for t in &world.targets {
        if let Some(&tid) = skr1.label_to_target.get(&t.label) {
            for root in &t.include_roots {
                inc_map
                    .entry(root.trim_end_matches('/').to_string())
                    .or_default()
                    .insert(tid);
            }
        }
    }
    let mut inc_dirs = Vec::new();
    let mut inc_adj = Vec::new();
    for (d, tids) in inc_map {
        inc_dirs.push(d);
        inc_adj.push(tids.into_iter().collect());
    }
    skr1.include_root_dirs = inc_dirs;
    skr1.include_root_targets = Csr::from_adj(&inc_adj);

    // Optionally populate Layer 3 `ListingDeps` if requested by scenario
    if faults.populate_listing_deps {
        let mut dir_pkgs: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut dir_tgts: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for t in &world.targets {
            if t.is_external {
                continue;
            }
            let pid = skr1.pkg_to_id.get(&t.pkg).copied();
            let tid = skr1.label_to_target.get(&t.label).copied();
            for dir in &t.glob_dirs {
                let norm = dir.trim_end_matches('/').to_string();
                if let Some(p) = pid {
                    dir_pkgs.entry(norm.clone()).or_default().insert(p);
                }
                if let Some(id) = tid {
                    dir_tgts.entry(norm).or_default().insert(id);
                }
            }
        }
        let all_dirs: BTreeSet<String> = dir_pkgs
            .keys()
            .chain(dir_tgts.keys())
            .cloned()
            .collect();
        let mut paths = Vec::new();
        let mut pkg_adj = Vec::new();
        let mut tgt_adj = Vec::new();
        for d in all_dirs {
            paths.push(d.clone());
            pkg_adj.push(
                dir_pkgs
                    .get(&d)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default(),
            );
            tgt_adj.push(
                dir_tgts
                    .get(&d)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default(),
            );
        }
        skr1.listing_dir_paths = paths;
        skr1.listing_dir_pkgs = Csr::from_adj(&pkg_adj);
        skr1.listing_dir_targets = Csr::from_adj(&tgt_adj);
        skr1.feature_flags |= FEAT_LISTING_DEPS;
    }

    // Apply feature-strip faults
    if faults.drop_target_meta {
        skr1.feature_flags &= !FEAT_TARGET_META;
    }
    if faults.drop_workspace_complete {
        skr1.feature_flags &= !FEAT_WORKSPACE_COMPLETE;
    }
    if faults.drop_file_deps {
        skr1.feature_flags &= !FEAT_FILE_DEPS;
    }
    if faults.drop_include_roots {
        skr1.feature_flags &= !FEAT_INCLUDE_ROOTS;
    }
    if !faults.include_declared_overlay {
        skr1.feature_flags &= !FEAT_DECLARED_OVERLAY;
    } else if faults.drop_overlay_action.is_some() {
        // Keep global feature bit ON while leaving 1 action uncovered (A27b partial overlay!)
        skr1.feature_flags |= FEAT_DECLARED_OVERLAY;
    }
    skr1.rebuild_lookups();

    // 4. Call the REAL production `Tgr1Index::from_skr1`!
    let tgr1 = Tgr1Index::from_skr1(&skr1);
    (g, aidx, skr1, tgr1)
}

fn path_to_label(world: &ModelWorld, rel_path: &str) -> String {
    if let Some(pkg) = world.containing_pkg(rel_path) {
        if pkg.is_empty() {
            format!("//:{rel_path}")
        } else if let Some(rest) = rel_path.strip_prefix(&format!("{pkg}/")) {
            format!("//{pkg}:{rest}")
        } else {
            format!("//{pkg}:{rel_path}")
        }
    } else if let Some((dir, file)) = rel_path.rsplit_once('/') {
        format!("//{dir}:{file}")
    } else {
        format!("//:{rel_path}")
    }
}
