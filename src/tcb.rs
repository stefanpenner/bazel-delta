#![forbid(unsafe_code)]
//! Isolated Unified Impact Decision & Policy Kernel (`bazel-delta` TCB).
//!
//! Pure, deterministic, zero-I/O, `rustfmt`-clean soundness core (~450 code LOC).
//! Paired with `src/merkle.rs` (injective Merkle/SCC hashing, verified snapshot merge-diff,
//! and bounds-checked CSR/BFS primitives, re-exported below).

use std::collections::{BTreeSet, HashSet};

use serde::{Deserialize, Serialize};

use crate::glob::matches_glob;
pub use crate::wire::TcbError;

pub use crate::merkle::{
    NodeContentDigest, SccMemberInput, SnapshotDiff, csr_neighbors, diff_sorted_entries,
    hash_merkle_node, hash_merkle_node_mut, hash_merkle_scc, reverse_bfs_graph, validate_csr,
    validate_sorted_labels,
};

/// Scope classification for a single commit/item (matches `git-mq` JSON v1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum ImpactMode {
    Scoped,
    #[default]
    Barrier,
}

/// Low-cardinality cause classification whenever an item falls back to `ImpactMode::Barrier`.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, Default,
)]
#[serde(rename_all = "snake_case")]
pub enum BarrierClass {
    #[default]
    None,
    Structural,
    MqBarrierTag,
    ModuleRef,
    Untracked,
    ErrorOrTimeout,
}

/// Full impact result for one candidate change (matches `git-mq` JSON v1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct ItemImpact {
    pub mode: ImpactMode,
    #[serde(default)]
    pub barrier_class: BarrierClass,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(default)]
    pub affected: Vec<String>,
    #[serde(default)]
    pub verify: Vec<String>,
}

impl ItemImpact {
    pub fn barrier_with(class: BarrierClass, reason: impl Into<String>) -> Self {
        Self {
            mode: ImpactMode::Barrier,
            barrier_class: class,
            reason: Some(reason.into()),
            affected: Vec::new(),
            verify: Vec::new(),
        }
    }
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
        let mut s = crate::label::posix_path(raw).into_owned();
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

/// Segment-boundary external repo match (exact, base before `+`/`~`, or suffix after `+`/`~`).
pub fn ext_repo_matches(canonical_name: &str, changed_repo: &str) -> bool {
    !canonical_name.is_empty()
        && !changed_repo.is_empty()
        && (canonical_name == changed_repo
            || canonical_name
                .split(['+', '~'])
                .next()
                .is_some_and(|b| b == changed_repo)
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
// T5: Shared Reverse-Index Evaluation Outcome Types (Evaluated by `Tgr1Index`)
// ===========================================================================

#[derive(Debug, Clone, Copy)]
pub enum DriftInput<'a> {
    Available(&'a [CanonicalChange]),
    Unavailable,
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
