#![forbid(unsafe_code)]
//! Isolated Unified Impact Decision & Policy Kernel (`bazel-delta` TCB).
//!
//! Pure, deterministic, zero-I/O, `rustfmt`-clean soundness core (~450 code LOC).
//! Paired with `src/merkle.rs` (injective Merkle/SCC hashing, verified snapshot merge-diff,
//! and bounds-checked CSR/BFS primitives, re-exported below).

use std::collections::{BTreeSet, HashSet};

use rustc_hash::FxHashSet;
use thiserror::Error;

use crate::glob::matches_glob;
use crate::mq_impact::{BarrierClass, ImpactMode, ItemImpact};

pub use crate::merkle::{
    NodeContentDigest, SccMemberInput, SnapshotDiff, csr_neighbors, diff_sorted_entries,
    hash_merkle_node, hash_merkle_node_mut, hash_merkle_scc, reverse_bfs_graph, validate_csr,
    validate_sorted_labels,
};

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum TcbError {
    #[error("invalid workspace-relative path: {0:?}")]
    InvalidPath(String),
    #[error("unsupported or unexpanded git change status: {0:?}")]
    UnsupportedGitStatus(Option<u8>),
    #[error("unsorted or duplicate label at index {index}: {label:?}")]
    UnsortedOrDuplicateLabel { index: usize, label: String },
    #[error("CSR `{name}` invalid: {detail}")]
    InvalidCsr { name: &'static str, detail: String },
    #[error("BFS seed {seed} out of bounds (num_nodes={num_nodes})")]
    SeedOutOfBounds { seed: u32, num_nodes: usize },
    #[error("conflicting mq-impact paths and file_changes: {0}")]
    ConflictingMqPaths(String),
    #[error("metadata-dependent filter applied to metadata-less JSON snapshot")]
    MissingSnapshotMetadata,
}

// ===========================================================================
// T1: Canonical Paths, Change Kinds, Root Globals & External Repo Matching
// ===========================================================================

/// Validated workspace-relative POSIX path (no traversal, NUL, or lossy whitespace trim).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonicalPath(String);

impl CanonicalPath {
    pub fn parse(raw: &str) -> Result<Self, TcbError> {
        if raw.is_empty() || raw.contains('\0') {
            return Err(TcbError::InvalidPath(raw.to_string()));
        }
        let mut s = raw.replace('\\', "/");
        while let Some(rest) = s.strip_prefix("./") {
            s = rest.to_string();
        }
        let ok = !s.is_empty()
            && !s.starts_with('/')
            && !s.ends_with('/')
            && s.split('/')
                .all(|seg| !seg.is_empty() && seg != "." && seg != "..");
        if ok {
            Ok(Self(s))
        } else {
            Err(TcbError::InvalidPath(raw.to_string()))
        }
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChangeKind {
    Added,
    Modified,
    Deleted,
    TypeChanged,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalChange {
    pub kind: ChangeKind,
    pub path: CanonicalPath,
}

/// Fail-closed Git status parser: rejects unexpanded renames (`R`), copies (`C`), and unknown bytes.
pub fn parse_git_status_strict(byte: Option<u8>) -> Result<ChangeKind, TcbError> {
    match byte {
        Some(b'A') => Ok(ChangeKind::Added),
        Some(b'M') => Ok(ChangeKind::Modified),
        Some(b'D') => Ok(ChangeKind::Deleted),
        Some(b'T') => Ok(ChangeKind::TypeChanged),
        other => Err(TcbError::UnsupportedGitStatus(other)),
    }
}

pub fn build_file_package(path: &str) -> Option<&str> {
    if path == "BUILD" || path == "BUILD.bazel" {
        Some("")
    } else {
        path.strip_suffix("/BUILD.bazel")
            .or_else(|| path.strip_suffix("/BUILD"))
    }
}

#[inline]
pub fn is_build_file(path: &str) -> bool {
    build_file_package(path).is_some()
}

#[inline]
pub fn is_bzl_file(path: &str) -> bool {
    path.ends_with(".bzl")
}

/// Root-relative global build configuration files (excludes `MODULE.bazel.lock`, governed by T2).
pub fn is_root_global(path: &str, extra_globs: &[String]) -> bool {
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
            | ".bazelignore"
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

/// Segment-boundary external repo match (exact, base before `+`/`~`, or suffix after `+`/`~`).
pub fn ext_repo_matches(canonical_name: &str, changed_repo: &str) -> bool {
    !canonical_name.is_empty()
        && !changed_repo.is_empty()
        && (canonical_name == changed_repo
            || canonical_name
                .split(['+', '~'])
                .next()
                .is_some_and(|b| !b.is_empty() && b == changed_repo)
            || canonical_name
                .strip_suffix(changed_repo)
                .is_some_and(|p| p.ends_with('+') || p.ends_with('~')))
}

/// Conservative Bazel regex superset of `ext_repo_matches`: `ext_repo_matches(n, r) => regex(@@n//:x)`.
pub fn build_external_pushdown_regex(changed_repos: &[String]) -> String {
    let mut alt = String::new();
    for (i, repo) in changed_repos.iter().enumerate() {
        if i > 0 {
            alt.push('|');
        }
        for ch in repo.chars() {
            if ".+*?^$()[]{}|\\".contains(ch) {
                alt.push('\\');
            }
            alt.push(ch);
        }
    }
    format!(r"^@@([^/]*[+~])?({alt})([+~][^/]*)?//")
}

// ===========================================================================
// T2: Strict Lockfile Semantics (Unrepresentable Contradictions)
// ===========================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LockChange {
    /// `MODULE.bazel.lock` bytes are identical between base and head (or absent on both sides).
    Unchanged,
    /// `MODULE.bazel.lock` bytes changed and strict parsing attributed the exact changed repos
    /// (may be empty for a formatting-only edit).
    ChangedExact(Vec<String>),
    /// `MODULE.bazel.lock` was added/removed, failed strict parsing, or changed global metadata.
    Global,
}

// ===========================================================================
// T5: Pure Raw SKR1 4-Layer + Stale-Drift Evaluator (Zero Filtering)
// ===========================================================================

#[derive(Debug, Clone, Copy)]
pub enum DriftInput<'a> {
    Available(&'a [CanonicalChange]),
    Unavailable,
}

pub struct Skr1EvalRequest<'a> {
    pub baseline_sha: &'a str,
    pub base_sha: &'a str,
    pub index_flags_hash: &'a str,
    pub pr_flags_hash: &'a str,
    pub require_flags_match: bool,
    pub allow_stale_drift_widening: bool,
    pub drift: DriftInput<'a>,
    pub pr_changes: &'a [CanonicalChange],
    pub lock: &'a LockChange,
    pub extra_full_globs: &'a [String],
    pub include_suites: &'a [String],
    /// True when callers need exact per-target filtering (`--rule-class`, non-`manual`
    /// `--exclude-tag`, or `--include-manual`) that `//pkg:all` wildcards cannot satisfy.
    pub needs_exact_patterns: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Skr1RawOutcome {
    Resolved {
        raw_target_ids: BTreeSet<u32>,
        wildcards: BTreeSet<String>,
        full_rebuild: bool,
        widened_actions: usize,
    },
    Fallback(String),
}

pub trait Skr1FactView {
    fn has_file_deps(&self) -> bool;
    fn has_listing_deps(&self) -> bool;
    fn action_has_declared_overlay(&self, act_id: u32) -> bool;
    fn has_indexed_suite(&self, suite: &str) -> bool;
    fn action_discovers_inputs(&self, act_id: u32) -> bool;
    fn seed_artifacts_for_paths(&self, paths: &[&str]) -> Vec<u32>;
    fn outputs_for_targets(&self, target_ids: &BTreeSet<u32>) -> Vec<u32>;
    fn bfs_actions(
        &self,
        seeds: &[u32],
        widened: &FxHashSet<u32>,
    ) -> (FxHashSet<u32>, BTreeSet<u32>);
    fn file_dep_lookup(&self, path: &str) -> Option<(Vec<String>, Vec<u32>)>;
    fn listing_dir_lookup(&self, dir: &str) -> Option<(Vec<String>, Vec<u32>)>;
    fn nearest_ancestor_pkg(&self, pkg: &str) -> Option<&str>;
    fn containing_pkg(&self, path: &str) -> Option<&str>;
    fn matching_ext_repo_targets(&self, changed_repo: &str) -> Option<Vec<u32>>;
    fn include_root_targets_for_path(&self, path: &str) -> Vec<u32>;
}

fn pkg_wildcard(pkg: &str) -> String {
    if pkg.is_empty() {
        "//:all".into()
    } else {
        format!("//{pkg}:all")
    }
}

pub fn eval_skr1_raw(view: &impl Skr1FactView, req: &Skr1EvalRequest<'_>) -> Skr1RawOutcome {
    let fb = Skr1RawOutcome::Fallback;
    let non_default_idx_flags =
        !req.index_flags_hash.is_empty() && req.index_flags_hash != "default";
    if (req.require_flags_match || non_default_idx_flags)
        && (req.index_flags_hash.is_empty()
            || req.pr_flags_hash.is_empty()
            || req.index_flags_hash != req.pr_flags_hash)
    {
        return fb(format!(
            "flags mismatch: index={} pr={}",
            req.index_flags_hash, req.pr_flags_hash
        ));
    }
    if req.baseline_sha.is_empty()
        || req.base_sha.is_empty()
        || req.baseline_sha == "HEAD"
        || req.base_sha == "HEAD"
    {
        return fb("unauthenticated baseline_sha or base_sha".into());
    }
    if let Some(s) = req
        .include_suites
        .iter()
        .find(|s| !view.has_indexed_suite(s))
    {
        return fb(format!("requested suite `{s}` not indexed"));
    }

    // 1. Stale drift guard (baseline_sha != base_sha).
    let widened_actions = if req.baseline_sha != req.base_sha {
        if !req.allow_stale_drift_widening {
            return fb("stale index and widening disabled".into());
        }
        let DriftInput::Available(drift_changes) = req.drift else {
            return fb("stale index with unavailable drift".into());
        };
        let mut drift_paths = Vec::with_capacity(drift_changes.len());
        for ch in drift_changes {
            let p = ch.path.as_str();
            if is_root_global(p, req.extra_full_globs)
                || is_build_file(p)
                || is_bzl_file(p)
                || p == "MODULE.bazel.lock"
            {
                return fb(format!("structural drift: {p}"));
            }
            if ch.kind != ChangeKind::Modified {
                return fb(format!("non-modify drift ({:?}): {p}", ch.kind));
            }
            drift_paths.push(p);
        }
        let (dirty, _) = view.bfs_actions(
            &view.seed_artifacts_for_paths(&drift_paths),
            &FxHashSet::default(),
        );
        if dirty
            .iter()
            .any(|&aid| view.action_discovers_inputs(aid) && !view.action_has_declared_overlay(aid))
        {
            return fb("stale drift hits discovers_inputs action without declared overlay".into());
        }
        dirty
    } else {
        FxHashSet::default()
    };

    // 2. Root-global full-rebuild triggers across ALL PR changes first.
    if req
        .pr_changes
        .iter()
        .any(|ch| is_root_global(ch.path.as_str(), req.extra_full_globs))
    {
        if req.needs_exact_patterns {
            return fb(
                "root-global trigger with exact filtering or --include-manual requires Bazel"
                    .into(),
            );
        }
        return Skr1RawOutcome::Resolved {
            raw_target_ids: BTreeSet::new(),
            wildcards: BTreeSet::new(),
            full_rebuild: true,
            widened_actions: widened_actions.len(),
        };
    }

    // 2b. Simultaneous multiple package-boundary changes alter both base & head ownership trees.
    let pkg_boundary_edits = req
        .pr_changes
        .iter()
        .filter(|ch| ch.kind != ChangeKind::Modified && is_build_file(ch.path.as_str()))
        .count();
    if pkg_boundary_edits > 1 {
        return fb("multiple package boundary additions/deletions in one PR require Bazel".into());
    }

    let (mut hit_tids, mut wildcards) = (BTreeSet::new(), BTreeSet::new());
    let mut action_seed_paths: Vec<&str> = Vec::with_capacity(req.pr_changes.len());

    // 3. Layer 4: Strict external repo invalidation (rejects contradictory lockfile states).
    let lockfile_in_pr = req
        .pr_changes
        .iter()
        .any(|ch| ch.path.as_str() == "MODULE.bazel.lock");
    match req.lock {
        LockChange::Unchanged => {
            if lockfile_in_pr {
                return fb("MODULE.bazel.lock changed without resolved LockChange".into());
            }
        }
        LockChange::Global => {
            return fb("MODULE.bazel.lock global or unparseable change".into());
        }
        LockChange::ChangedExact(repos) => {
            for repo in repos {
                match view.matching_ext_repo_targets(repo) {
                    Some(tids) => hit_tids.extend(tids),
                    None => {
                        return fb(format!(
                            "changed external repo `{repo}` has no SKR1 coverage"
                        ));
                    }
                }
            }
        }
    }

    // 4. Cumulative classification across all 4 SKR1 layers (never exclusive early-continue).
    for ch in req.pr_changes {
        let p = ch.path.as_str();
        action_seed_paths.push(p);

        let build_pkg = build_file_package(p);
        if let Some(pkg) = build_pkg {
            if ch.kind != ChangeKind::Deleted {
                wildcards.insert(pkg_wildcard(pkg));
            }
            if ch.kind != ChangeKind::Modified
                && let Some(anc) = view.nearest_ancestor_pkg(pkg)
            {
                wildcards.insert(pkg_wildcard(anc));
                seed_pkg_build_targets(view, anc, &mut hit_tids);
            }
        }
        // R4-#7: Always consult `file_dep_lookup(p)` regardless of file extension so symlinked
        // `.bzl`/`BUILD` referents (e.g. `shared/rules.star`) seed their loading packages & targets!
        if let Some((pkgs, tids)) = view.file_dep_lookup(p) {
            for lp in &pkgs {
                if ch.kind != ChangeKind::Deleted || build_pkg != Some(lp.as_str()) {
                    wildcards.insert(pkg_wildcard(lp));
                }
                seed_pkg_build_targets(view, lp, &mut hit_tids);
            }
            hit_tids.extend(tids);
        } else if is_bzl_file(p) {
            if !view.has_file_deps() {
                return fb(format!("no FileDeps layer for .bzl: {p}"));
            }
            if ch.kind != ChangeKind::Added {
                return fb(format!("unindexed .bzl modified: {p}"));
            }
        }
        if is_bzl_file(p) && !view.has_file_deps() {
            return fb(format!("no FileDeps layer for .bzl: {p}"));
        }
        if ch.kind != ChangeKind::Modified {
            if view.has_listing_deps() {
                let mut cur = p;
                loop {
                    let dir = cur.rsplit_once('/').map_or("", |(d, _)| d);
                    if let Some((pkgs, tids)) = view.listing_dir_lookup(dir) {
                        for lp in &pkgs {
                            wildcards.insert(pkg_wildcard(lp));
                            seed_pkg_build_targets(view, lp, &mut hit_tids);
                        }
                        hit_tids.extend(tids);
                    }
                    if dir.is_empty() {
                        break;
                    }
                    cur = dir;
                }
            } else if !is_build_file(p)
                && let Some(pkg) = view.containing_pkg(p)
            {
                wildcards.insert(pkg_wildcard(pkg));
                seed_pkg_build_targets(view, pkg, &mut hit_tids);
            }
            hit_tids.extend(view.include_root_targets_for_path(p));
        }
    }

    // 5. Wildcard guards: `//pkg:all` skips manual targets and ignores rule-class / custom tag filters.
    if !wildcards.is_empty() && (!req.include_suites.is_empty() || req.needs_exact_patterns) {
        return fb(
            "wildcards with exact filtering / suites / --include-manual require Bazel".into(),
        );
    }

    // 6. Transitive Action BFS from direct paths + outputs of Layer 2/3/4 hit targets.
    let mut seeds = view.seed_artifacts_for_paths(&action_seed_paths);
    if !hit_tids.is_empty() {
        seeds.extend(view.outputs_for_targets(&hit_tids));
    }
    if !seeds.is_empty() {
        let (_, act_tids) = view.bfs_actions(&seeds, &widened_actions);
        hit_tids.extend(act_tids);
    }

    Skr1RawOutcome::Resolved {
        raw_target_ids: hit_tids,
        wildcards,
        full_rebuild: false,
        widened_actions: widened_actions.len(),
    }
}

fn seed_pkg_build_targets(view: &impl Skr1FactView, pkg: &str, hit_tids: &mut BTreeSet<u32>) {
    for base in ["BUILD.bazel", "BUILD"] {
        let bp = if pkg.is_empty() {
            base.to_string()
        } else {
            format!("{pkg}/{base}")
        };
        if let Some((_, tids)) = view.file_dep_lookup(&bp) {
            hit_tids.extend(tids);
        }
    }
}

// ===========================================================================
// T6: Single Terminal Policy (`Diff` Filter & `mq-impact` Classifier)
// ===========================================================================

pub struct TargetFilter<'a> {
    pub rule_classes: &'a [String],
    pub include_tags: &'a [String],
    pub exclude_tags: &'a [String],
    pub allow_manual_label: &'a dyn Fn(&str) -> bool,
    pub drop_test_suites: bool,
}

pub fn target_matches_filter(
    label: &str,
    rule_class: &str,
    tags: &[String],
    f: &TargetFilter<'_>,
) -> bool {
    if f.drop_test_suites && f.rule_classes.is_empty() && rule_class == "test_suite" {
        return false;
    }
    if !f.rule_classes.is_empty() && !f.rule_classes.iter().any(|p| matches_glob(p, rule_class)) {
        return false;
    }
    if !f.include_tags.is_empty()
        && !f
            .include_tags
            .iter()
            .any(|inc| tags.iter().any(|t| t == inc))
    {
        return false;
    }
    !f.exclude_tags.iter().any(|ex| {
        !(ex == "manual" && (f.allow_manual_label)(label)) && tags.iter().any(|t| t == ex)
    })
}

/// Full-rebuild patterns: always preserves explicit `--include-suite` labels alongside `//...`.
pub fn full_rebuild_patterns(include_suites: &[String]) -> Vec<String> {
    let mut out = vec!["//...".to_string()];
    for s in include_suites
        .iter()
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        if !out.iter().any(|e| e == s) {
            out.push(s.to_string());
        }
    }
    out
}

pub struct MqTargetMeta<'a> {
    pub label: &'a str,
    pub rule_class: &'a str,
    pub is_test: bool,
    pub is_manual: bool,
    pub is_suite: bool,
    pub is_mq_barrier: bool,
    pub is_mq_always_verify: bool,
    pub is_mq_ignore_affected: bool,
    pub in_explicit_suite: bool,
}

#[inline]
pub fn is_test_rule_class(rc: &str) -> bool {
    rc.ends_with("_test") || rc.ends_with(" test")
}

#[inline]
pub fn is_buildable_rule_class(rc: &str) -> bool {
    !matches!(
        rc,
        "" | "source file"
            | "generated file"
            | "filegroup"
            | "test_suite"
            | "alias"
            | "config_setting"
            | "package_group"
    ) && !rc.ends_with("_flag")
}

pub fn precheck_mq_path(
    path: &str,
    extra_full_globs: &[String],
    barrier_globs: &[String],
    module_ref_files: &HashSet<String>,
    known_pkg: impl Fn(&str) -> bool,
) -> Option<(BarrierClass, String)> {
    if path == "MODULE.bazel.lock"
        || path == ".mq.toml"
        || is_root_global(path, extra_full_globs)
        || barrier_globs
            .iter()
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .any(|pat| matches_glob(pat, path))
    {
        return Some((
            BarrierClass::Structural,
            format!("barrier file changed: {path}"),
        ));
    }
    if let Some(pkg) = build_file_package(path) {
        if pkg.is_empty() {
            return Some((
                BarrierClass::Structural,
                format!("barrier file changed: {path}"),
            ));
        }
        if !known_pkg(pkg) {
            return Some((
                BarrierClass::Structural,
                format!("new Bazel package added: {path}"),
            ));
        }
    }
    module_ref_files.contains(path).then(|| {
        (
            BarrierClass::ModuleRef,
            format!("MODULE.bazel referenced file changed: {path}"),
        )
    })
}

pub fn validate_mq_item_paths(
    raw_paths: &[String],
    raw_file_changes: &[(String, String)],
) -> Result<(Vec<CanonicalPath>, Vec<CanonicalChange>), TcbError> {
    let paths: Vec<CanonicalPath> = raw_paths
        .iter()
        .map(|r| CanonicalPath::parse(r))
        .collect::<Result<_, _>>()?;
    let changes: Vec<CanonicalChange> = raw_file_changes
        .iter()
        .map(|(st, rp)| {
            let [status_byte] = st.as_bytes() else {
                return Err(TcbError::UnsupportedGitStatus(None));
            };
            Ok(CanonicalChange {
                kind: parse_git_status_strict(Some(*status_byte))?,
                path: CanonicalPath::parse(rp)?,
            })
        })
        .collect::<Result<_, _>>()?;
    if !paths.is_empty() && !changes.is_empty() {
        let pset: BTreeSet<&str> = paths.iter().map(CanonicalPath::as_str).collect();
        let cset: BTreeSet<&str> = changes.iter().map(|c| c.path.as_str()).collect();
        if pset != cset {
            return Err(TcbError::ConflictingMqPaths(format!(
                "paths ({}) != file_changes ({})",
                pset.len(),
                cset.len()
            )));
        }
    }
    Ok((paths, changes))
}

/// Single terminal `mq-impact` classifier:
/// precheck -> full_rebuild -> mq-barrier (before manual/ignore) -> Scoped.
pub fn classify_mq_item<'a>(
    precheck: Option<(BarrierClass, String)>,
    full_rebuild: bool,
    reached: impl IntoIterator<Item = MqTargetMeta<'a>>,
    wildcards: &BTreeSet<String>,
    always_verify: &BTreeSet<String>,
    ignore_affected: &HashSet<String>,
) -> ItemImpact {
    if let Some((class, reason)) = precheck {
        return ItemImpact::barrier_with(class, reason);
    }
    if full_rebuild {
        return ItemImpact::barrier_with(
            BarrierClass::Structural,
            "root build configuration changed",
        );
    }
    let mut affected: BTreeSet<String> = wildcards.clone();
    let mut verify: BTreeSet<String> = always_verify.clone();
    verify.extend(wildcards.iter().cloned());
    for t in reached {
        if !t.label.starts_with("//") {
            continue;
        }
        if t.is_mq_barrier {
            return ItemImpact::barrier_with(
                BarrierClass::MqBarrierTag,
                format!("reached mq-barrier target: {}", t.label),
            );
        }
        if t.is_suite {
            continue;
        }
        let ignored =
            t.is_mq_ignore_affected || t.is_mq_always_verify || ignore_affected.contains(t.label);
        if !ignored {
            affected.insert(t.label.to_string());
        }
        let is_test = t.is_test || is_test_rule_class(t.rule_class);
        if !ignored
            && ((is_test && (!t.is_manual || t.in_explicit_suite))
                || (!is_test && !t.is_manual && is_buildable_rule_class(t.rule_class)))
        {
            verify.insert(t.label.to_string());
        }
    }
    ItemImpact {
        mode: ImpactMode::Scoped,
        barrier_class: BarrierClass::None,
        reason: None,
        affected: affected.into_iter().collect(),
        verify: verify.into_iter().collect(),
    }
}
