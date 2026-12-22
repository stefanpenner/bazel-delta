//! `TGR1` — Collapsed Target Reverse Graph v1 (Pure TCB, `#![forbid(unsafe_code)]`, 0 I/O).
//!
//! Collapses Bazel's `Artifact -> DepSetOfFiles -> Action -> OutputArtifact -> Target` graph into
//! a compact, target-only reverse CSR graph (~50x smaller than `SKR1`, `< 2 ms` lookup, linear
//! `O(V + E)` scaling, and shortest-path `explain_path` traceability).
//!
//! Locked invariants (post-Codex-Astra spec v1.1):
//! - P0-1: `pruned_rdeps` for drift-activated pruned generated headers (exact least fixed point).
//! - P0-3: Full seed & edge contraction through eliminated external/aspect targets.
//! - P0-7 / S4: Direct `suite_members` CSR with transitive reverse `mq-barrier` suite expansion.
//! - P0-10: Operation-specific feature guards (`FEAT_INCLUDE_ROOTS`, `FEAT_LISTING_DEPS`, etc.).
//! - P0-11 / P1-15: Exact TreeArtifact path + component-wise ancestor directory walk through `""`.
//! - P0-12 / S6: Canonical `ext_repo_matches` lookup with fallback on unmatched repos.
//! - P0-16 / P0-17: Strict unsigned UTF-8 byte ordering, CRC32 over `header[0..12] || payload`,
//!   reserved feature/target flag bit rejection, full CSR validation, and exact EOF check.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Read;

use anyhow::{Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::merkle::{csr_neighbors, validate_csr};
use crate::skr1::{
    Csr, FEAT_DECLARED_OVERLAY, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_LISTING_DEPS,
    FEAT_TARGET_META, FEAT_WORKSPACE_COMPLETE, Skr1Index, TARGET_IS_MANUAL,
    TARGET_IS_MQ_ALWAYS_VERIFY, TARGET_IS_MQ_BARRIER, TARGET_IS_MQ_IGNORE_AFFECTED, TARGET_IS_TEST,
    TARGET_IS_TEST_SUITE, crc32_ieee_two_part,
};
use crate::tcb::{
    CanonicalChange, ChangeKind, DriftInput, LockChange, Skr1RawOutcome, build_file_package,
    ext_repo_matches, is_build_file, is_bzl_file, is_root_global,
};

pub const TGR1_MAGIC: &[u8; 4] = b"TGR1";
pub const TGR1_VERSION: u32 = 1;

const MAX_TGR1_DECOMPRESSED_BYTES: u64 = 256 * 1024 * 1024;
const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];

pub const TGR1_FEAT_FILE_DEPS: u32 = 1 << 0;
pub const TGR1_FEAT_LISTING_DEPS: u32 = 1 << 1;
pub const TGR1_FEAT_DECLARED_EXTRA: u32 = 1 << 2;
pub const TGR1_FEAT_INCLUDE_ROOTS: u32 = 1 << 3;
pub const TGR1_FEAT_TARGET_META: u32 = 1 << 4;
pub const TGR1_FEAT_WORKSPACE_COMPLETE: u32 = 1 << 5;
pub const TGR1_KNOWN_FEATURES: u32 = TGR1_FEAT_FILE_DEPS
    | TGR1_FEAT_LISTING_DEPS
    | TGR1_FEAT_DECLARED_EXTRA
    | TGR1_FEAT_INCLUDE_ROOTS
    | TGR1_FEAT_TARGET_META
    | TGR1_FEAT_WORKSPACE_COMPLETE;

pub const TGR1_TARGET_IS_TEST: u32 = 1 << 0;
pub const TGR1_TARGET_IS_MANUAL: u32 = 1 << 1;
pub const TGR1_TARGET_IS_MQ_BARRIER: u32 = 1 << 2;
pub const TGR1_TARGET_IS_MQ_ALWAYS_VERIFY: u32 = 1 << 3;
pub const TGR1_TARGET_IS_MQ_IGNORE_AFFECTED: u32 = 1 << 4;
pub const TGR1_TARGET_IS_TEST_SUITE: u32 = 1 << 5;
pub const TGR1_TARGET_DISCOVERS_INPUTS: u32 = 1 << 6;
pub const TGR1_KNOWN_TARGET_FLAGS: u32 = TGR1_TARGET_IS_TEST
    | TGR1_TARGET_IS_MANUAL
    | TGR1_TARGET_IS_MQ_BARRIER
    | TGR1_TARGET_IS_MQ_ALWAYS_VERIFY
    | TGR1_TARGET_IS_MQ_IGNORE_AFFECTED
    | TGR1_TARGET_IS_TEST_SUITE
    | TGR1_TARGET_DISCOVERS_INPUTS;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tgr1Target {
    pub label: String,
    pub pkg_id: u32,
    pub rule_class: String,
    pub flags: u32,
    pub tags: Vec<String>,
}

/// Pure, self-contained `TGR1` collapsed target reverse graph.
#[derive(Debug, Clone, Default)]
pub struct Tgr1Index {
    pub feature_flags: u32,
    pub created_at_secs: u64,
    pub baseline_sha: String,
    pub flags_hash: String,

    /// UTF-8 strictly sorted unique main-repo package paths (`""`, `"crates/foo"`, ...).
    pub packages: Vec<String>,
    /// Main-repo targets (unique labels).
    pub targets: Vec<Tgr1Target>,
    /// Direct `suite_tid -> [member_tids]` (includes nested suites & `$implicit_tests`, S4).
    pub suite_members: Csr,
    /// Collapsed active reverse edges: `producer_tid -> [direct_consumer_tids]`.
    pub target_rdeps: Csr,
    /// Collapsed pruned reverse edges: `producer_tid -> [discovering_consumer_tids]` (P0-1).
    pub pruned_rdeps: Csr,

    /// UTF-8 sorted source files (discovered + FilesToBuild + symlinks) -> direct target IDs.
    pub file_paths: Vec<String>,
    pub file_targets: Csr,

    /// UTF-8 sorted pruned source files (`declared \ discovered`) -> discovering target IDs.
    pub pruned_file_paths: Vec<String>,
    pub pruned_file_targets: Csr,

    /// UTF-8 sorted `BUILD`/`.bzl` paths -> loading packages & targets.
    pub file_dep_paths: Vec<String>,
    pub file_dep_pkgs: Csr,
    pub file_dep_targets: Csr,

    /// UTF-8 sorted canonical directories (no trailing `/`, root `""`) ->
    /// `glob()` listing pkgs/targets, C++ include-root targets, and TreeArtifact targets.
    pub dir_paths: Vec<String>,
    pub dir_listing_pkgs: Csr,
    pub dir_listing_targets: Csr,
    pub dir_include_targets: Csr,
    pub dir_tree_targets: Csr,

    /// UTF-8 sorted external repository names -> first retained main-repo target IDs.
    pub ext_repo_names: Vec<String>,
    pub ext_repo_targets: Csr,

    // Derived in-memory indices (computed on decode via `rebuild_derived`, never serialized — S3).
    pub pkg_targets: Csr,
    pub member_to_suites: Csr,
    pub label_to_target: FxHashMap<String, u32>,
}

/// Evaluation request for `Tgr1Index::eval_raw`.
pub struct Tgr1EvalRequest<'a> {
    pub base_sha: &'a str,
    pub pr_flags_hash: &'a str,
    pub require_flags_match: bool,
    pub allow_stale_drift_widening: bool,
    pub drift: DriftInput<'a>,
    pub pr_changes: &'a [CanonicalChange],
    pub lock: &'a LockChange,
    pub extra_full_globs: &'a [String],
    pub include_suites: &'a [String],
    pub needs_exact_patterns: bool,
    /// When true (`mq-impact` at `base_sha`), subpackage `BUILD` edits & new files in existing
    /// packages seed concrete `base_sha` rules via `pkg_targets` instead of failing on wildcards.
    pub base_sha_mq_mode: bool,
}

impl Tgr1Index {
    /// Recomputes derived lookup structures (`pkg_targets`, `member_to_suites`, `label_to_target`).
    pub fn rebuild_derived(&mut self) {
        let mut pkg_adj: Vec<Vec<u32>> = vec![Vec::new(); self.packages.len()];
        let mut lbl_map =
            FxHashMap::with_capacity_and_hasher(self.targets.len(), Default::default());
        for (i, t) in self.targets.iter().enumerate() {
            let tid = i as u32;
            lbl_map.insert(t.label.clone(), tid);
            if (t.pkg_id as usize) < pkg_adj.len() {
                pkg_adj[t.pkg_id as usize].push(tid);
            }
        }
        let mut m2s: Vec<Vec<u32>> = vec![Vec::new(); self.targets.len()];
        for suite_tid in 0..self.targets.len() {
            for &member_tid in self.suite_members.neighbors(suite_tid) {
                if (member_tid as usize) < m2s.len() {
                    m2s[member_tid as usize].push(suite_tid as u32);
                }
            }
        }
        for row in &mut m2s {
            row.sort_unstable();
            row.dedup();
        }
        self.pkg_targets = Csr::from_adj(&pkg_adj);
        self.member_to_suites = Csr::from_adj(&m2s);
        self.label_to_target = lbl_map;
    }

    /// Binary searches a strictly UTF-8-sorted key slice.
    #[inline]
    fn find_sorted(keys: &[String], needle: &str) -> Option<usize> {
        keys.binary_search_by(|k| k.as_bytes().cmp(needle.as_bytes()))
            .ok()
    }

    pub fn pkg_id(&self, pkg: &str) -> Option<u32> {
        Self::find_sorted(&self.packages, pkg).map(|i| i as u32)
    }

    pub fn has_suite(&self, suite: &str) -> bool {
        self.label_to_target.get(suite).is_some_and(|&tid| {
            let t = &self.targets[tid as usize];
            (t.flags & TGR1_TARGET_IS_TEST_SUITE) != 0 || t.rule_class == "test_suite"
        })
    }

    /// Transitively expands explicit `test_suite` labels into all member target IDs.
    pub fn expand_suites(&self, suites: &[String]) -> BTreeSet<u32> {
        let mut out = BTreeSet::new();
        let mut q = VecDeque::new();
        for s in suites {
            if let Some(&tid) = self.label_to_target.get(s.as_str()) {
                q.push_back(tid);
            }
        }
        let mut visited: FxHashSet<u32> = FxHashSet::default();
        while let Some(cur) = q.pop_front() {
            if !visited.insert(cur) {
                continue;
            }
            for &m in self.suite_members.neighbors(cur as usize) {
                let mt = &self.targets[m as usize];
                if (mt.flags & TGR1_TARGET_IS_TEST_SUITE) != 0 || mt.rule_class == "test_suite" {
                    q.push_back(m);
                } else {
                    out.insert(m);
                }
            }
        }
        out
    }

    /// P0-7: Transitively expands reached target IDs to any containing `mq-barrier` `test_suite`
    /// (including nested suites and implicit suite members) BEFORE stripping `manual`.
    pub fn expand_barrier_suites(&self, raw_ids: &mut BTreeSet<u32>) {
        let mut q: VecDeque<u32> = raw_ids.iter().copied().collect();
        let mut seen: FxHashSet<u32> = raw_ids.iter().copied().collect();
        while let Some(cur) = q.pop_front() {
            for &suite_tid in self.member_to_suites.neighbors(cur as usize) {
                if seen.insert(suite_tid) {
                    q.push_back(suite_tid);
                    if (self.targets[suite_tid as usize].flags & TGR1_TARGET_IS_MQ_BARRIER) != 0 {
                        raw_ids.insert(suite_tid);
                    }
                }
            }
        }
    }

    /// Returns nearest containing package ID for `path`.
    pub fn containing_pkg_id(&self, path: &str) -> Option<u32> {
        let mut cur = path;
        loop {
            let dir = cur.rsplit_once('/').map_or("", |(d, _)| d);
            if let Some(pid) = self.pkg_id(dir) {
                return Some(pid);
            }
            if dir.is_empty() {
                return None;
            }
            cur = dir;
        }
    }

    /// Returns nearest strict ancestor package ID for `pkg`.
    pub fn nearest_ancestor_pkg_id(&self, pkg: &str) -> Option<u32> {
        if pkg.is_empty() {
            return None;
        }
        let mut cur = pkg;
        loop {
            let parent = cur.rsplit_once('/').map_or("", |(d, _)| d);
            if let Some(pid) = self.pkg_id(parent) {
                return Some(pid);
            }
            if parent.is_empty() {
                return None;
            }
            cur = parent;
        }
    }

    pub fn is_in_listed_dir(&self, path: &str) -> bool {
        let mut cur = path;
        loop {
            let dir = cur.rsplit_once('/').map_or("", |(d, _)| d);
            if let Some(di) = Self::find_sorted(&self.dir_paths, dir)
                && (!self.dir_listing_pkgs.neighbors(di).is_empty()
                    || !self.dir_listing_targets.neighbors(di).is_empty())
            {
                return true;
            }
            if dir.is_empty() {
                return false;
            }
            cur = dir;
        }
    }

    /// Returns the shortest collapsed target dependency chain explaining why `source_path`
    /// reaches `target_label` (Catch #4 traceability, covering Layer 1 files/trees and
    /// Layer 2 `BUILD`/`.bzl` `file_dep_paths`).
    pub fn explain_path(&self, source_path: &str, target_label: &str) -> Option<Vec<String>> {
        let &goal = self.label_to_target.get(target_label)?;
        let mut seeds = BTreeSet::new();
        self.collect_direct_active_seeds(source_path, &mut seeds);
        if let Some(fi) = Self::find_sorted(&self.file_dep_paths, source_path) {
            for &pid in self.file_dep_pkgs.neighbors(fi) {
                seeds.extend(self.pkg_targets.neighbors(pid as usize));
                self.seed_pkg_build_file_deps(&self.packages[pid as usize], &mut seeds);
            }
            seeds.extend(self.file_dep_targets.neighbors(fi));
        }
        if seeds.is_empty() {
            return None;
        }
        let mut parent: FxHashMap<u32, Option<u32>> = FxHashMap::default();
        let mut q = VecDeque::new();
        for &s in &seeds {
            parent.insert(s, None);
            q.push_back(s);
        }
        while let Some(u) = q.pop_front() {
            if u == goal {
                let mut chain = Vec::new();
                let mut cur = Some(u);
                while let Some(node) = cur {
                    chain.push(self.targets[node as usize].label.clone());
                    cur = parent.get(&node).copied().flatten();
                }
                chain.push(source_path.to_string());
                chain.reverse();
                return Some(chain);
            }
            for &v in self.target_rdeps.neighbors(u as usize) {
                if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(v) {
                    e.insert(Some(u));
                    q.push_back(v);
                }
            }
        }
        None
    }

    /// Collects direct active seeds for `path` (exact `files` + exact/ancestor `dir_tree_targets`).
    fn collect_direct_active_seeds(&self, path: &str, out: &mut BTreeSet<u32>) {
        if let Some(fi) = Self::find_sorted(&self.file_paths, path) {
            out.extend(self.file_targets.neighbors(fi));
        }
        // P0-11: Check exact path PLUS component-wise ancestors for TreeArtifacts!
        if let Some(di) = Self::find_sorted(&self.dir_paths, path) {
            out.extend(self.dir_tree_targets.neighbors(di));
        }
        let mut cur = path;
        loop {
            let dir = cur.rsplit_once('/').map_or("", |(d, _)| d);
            if let Some(di) = Self::find_sorted(&self.dir_paths, dir) {
                out.extend(self.dir_tree_targets.neighbors(di));
            }
            if dir.is_empty() {
                break;
            }
            cur = dir;
        }
    }

    /// Cycle-safe reverse BFS on `target_rdeps` (plus `pruned_rdeps ∩ dirty` when `dirty` is set).
    fn bfs_targets(&self, seeds: &BTreeSet<u32>, dirty: Option<&FxHashSet<u32>>) -> BTreeSet<u32> {
        let mut reached = BTreeSet::new();
        let mut q = VecDeque::new();
        for &s in seeds {
            if (s as usize) < self.targets.len() && reached.insert(s) {
                q.push_back(s);
            }
        }
        while let Some(u) = q.pop_front() {
            for &v in csr_neighbors(
                &self.target_rdeps.offsets,
                &self.target_rdeps.edges,
                u as usize,
            ) {
                if (v as usize) < self.targets.len() && reached.insert(v) {
                    q.push_back(v);
                }
            }
            if let Some(d) = dirty {
                for &v in csr_neighbors(
                    &self.pruned_rdeps.offsets,
                    &self.pruned_rdeps.edges,
                    u as usize,
                ) {
                    if d.contains(&v) && (v as usize) < self.targets.len() && reached.insert(v) {
                        q.push_back(v);
                    }
                }
            }
        }
        reached
    }

    /// Pure raw `TGR1` evaluator implementing locked invariants I1–I5 and P0-1..P0-17.
    pub fn eval_raw(&self, req: &Tgr1EvalRequest<'_>) -> Skr1RawOutcome {
        let fb = Skr1RawOutcome::Fallback;

        // I1: Authenticated revision identity (reject empty or symbolic HEAD).
        if self.baseline_sha.is_empty()
            || req.base_sha.is_empty()
            || self.baseline_sha == "HEAD"
            || req.base_sha == "HEAD"
        {
            return fb("unauthenticated baseline_sha or base_sha".into());
        }
        let non_default_idx_flags =
            !self.flags_hash.is_empty() && self.flags_hash != "default";
        if (req.require_flags_match || non_default_idx_flags)
            && (self.flags_hash.is_empty()
                || req.pr_flags_hash.is_empty()
                || self.flags_hash != req.pr_flags_hash)
        {
            return fb(format!(
                "flags hash mismatch: index={} vs pr={}",
                self.flags_hash, req.pr_flags_hash
            ));
        }
        for s in req.include_suites {
            if !self.has_suite(s) {
                return fb(format!("requested test_suite {s} not indexed in TGR1"));
            }
        }

        // I2: Stale-drift widening without Action IDs (Codex Astra exact least fixed point).
        let is_stale = self.baseline_sha != req.base_sha;
        let dirty_targets: Option<FxHashSet<u32>> = if is_stale {
            if !req.allow_stale_drift_widening {
                return fb(format!(
                    "stale TGR1 ({} != {}) and widening disabled",
                    self.baseline_sha, req.base_sha
                ));
            }
            let drift_changes = match req.drift {
                DriftInput::Available(c) => c,
                DriftInput::Unavailable => {
                    return fb(format!(
                        "stale TGR1 ({} != {}) with unavailable drift diff",
                        self.baseline_sha, req.base_sha
                    ));
                }
            };
            let mut drift_seeds = BTreeSet::new();
            for ch in drift_changes {
                let p = ch.path.as_str();
                if is_root_global(p, req.extra_full_globs)
                    || is_build_file(p)
                    || is_bzl_file(p)
                    || p == "MODULE.bazel.lock"
                {
                    return fb(format!(
                        "structural drift in {}..{}: {p}",
                        self.baseline_sha, req.base_sha
                    ));
                }
                if ch.kind != ChangeKind::Modified {
                    return fb(format!(
                        "non-modify drift ({:?}) in {}..{}: {p}",
                        ch.kind, self.baseline_sha, req.base_sha
                    ));
                }
                self.collect_direct_active_seeds(p, &mut drift_seeds);
            }
            let dirty = self.bfs_targets(&drift_seeds, None);
            if (self.feature_flags & TGR1_FEAT_DECLARED_EXTRA) == 0
                && dirty.iter().any(|&tid| {
                    (self.targets[tid as usize].flags & TGR1_TARGET_DISCOVERS_INPUTS) != 0
                })
            {
                return fb(
                    "stale drift hits discovers_inputs target without FEAT_DECLARED_EXTRA".into(),
                );
            }
            Some(dirty.into_iter().collect())
        } else {
            None
        };

        // Root-global full-rebuild trigger check across all PR changes.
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
                widened_actions: dirty_targets.as_ref().map_or(0, FxHashSet::len),
            };
        }

        // Simultaneous multiple package-boundary changes alter ownership trees.
        let pkg_boundary_edits = req
            .pr_changes
            .iter()
            .filter(|ch| ch.kind != ChangeKind::Modified && is_build_file(ch.path.as_str()))
            .count();
        if pkg_boundary_edits > 1 {
            return fb(
                "multiple package boundary additions/deletions in one PR require Bazel".into(),
            );
        }

        let mut seeds = BTreeSet::new();
        let mut wildcards = BTreeSet::new();

        // Layer 4: Strict external repo invalidation (P0-12).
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
                    let mut matched = false;
                    for (ri, name) in self.ext_repo_names.iter().enumerate() {
                        if ext_repo_matches(name, repo) {
                            matched = true;
                            seeds.extend(self.ext_repo_targets.neighbors(ri));
                        }
                    }
                    if !matched {
                        return fb(format!(
                            "changed external repo `{repo}` has no TGR1 coverage"
                        ));
                    }
                }
            }
        }

        let has_file_deps = (self.feature_flags & TGR1_FEAT_FILE_DEPS) != 0;
        let has_listing_deps = (self.feature_flags & TGR1_FEAT_LISTING_DEPS) != 0;
        let has_include_roots = (self.feature_flags & TGR1_FEAT_INCLUDE_ROOTS) != 0;

        // Cumulative 4-layer seeding (I4: never early-continue between layers).
        for ch in req.pr_changes {
            let p = ch.path.as_str();
            self.collect_direct_active_seeds(p, &mut seeds);
            if let Some(ref dirty) = dirty_targets
                && let Some(pi) = Self::find_sorted(&self.pruned_file_paths, p)
            {
                for &tid in self.pruned_file_targets.neighbors(pi) {
                    if dirty.contains(&tid) {
                        seeds.insert(tid);
                    }
                }
            }

            let build_pkg = build_file_package(p);
            if let Some(pkg) = build_pkg {
                if ch.kind != ChangeKind::Deleted {
                    wildcards.insert(pkg_wildcard(pkg));
                }
                if let Some(pid) = self.pkg_id(pkg) {
                    seeds.extend(self.pkg_targets.neighbors(pid as usize));
                }
                if ch.kind != ChangeKind::Modified
                    && let Some(anc_pid) = self.nearest_ancestor_pkg_id(pkg)
                {
                    let anc = &self.packages[anc_pid as usize];
                    wildcards.insert(pkg_wildcard(anc));
                    seeds.extend(self.pkg_targets.neighbors(anc_pid as usize));
                    self.seed_pkg_build_file_deps(anc, &mut seeds);
                }
            }
            // R4-#7: Always consult `file_dep_paths` regardless of filename extension so
            // symlinked `.bzl`/`BUILD` referents (e.g. `shared/rules.star`) seed loading packages!
            if is_bzl_file(p) && !has_file_deps {
                return fb(format!("no FileDeps layer for .bzl: {p}"));
            }
            if let Some(fi) = Self::find_sorted(&self.file_dep_paths, p) {
                for &pid in self.file_dep_pkgs.neighbors(fi) {
                    let lp = &self.packages[pid as usize];
                    if ch.kind != ChangeKind::Deleted || build_pkg != Some(lp.as_str()) {
                        wildcards.insert(pkg_wildcard(lp));
                    }
                    seeds.extend(self.pkg_targets.neighbors(pid as usize));
                    self.seed_pkg_build_file_deps(lp, &mut seeds);
                }
                seeds.extend(self.file_dep_targets.neighbors(fi));
            } else if is_bzl_file(p) && ch.kind != ChangeKind::Added {
                return fb(format!("unindexed .bzl modified: {p}"));
            }

            if ch.kind != ChangeKind::Modified {
                // Bazel `glob()` never crosses subpackage boundaries, whereas C++ `-I`/`-iquote`
                // include roots do. Stop `dir_listing` at `containing_pkg`; walk `dir_include` to `""`.
                let stop_listing_pkg = self
                    .containing_pkg_id(p)
                    .map(|pid| self.packages[pid as usize].as_str());
                let mut inside_pkg = true;
                let mut cur = p;
                loop {
                    let dir = cur.rsplit_once('/').map_or("", |(d, _)| d);
                    if let Some(di) = Self::find_sorted(&self.dir_paths, dir) {
                        if inside_pkg && has_listing_deps {
                            for &pid in self.dir_listing_pkgs.neighbors(di) {
                                let lp = &self.packages[pid as usize];
                                wildcards.insert(pkg_wildcard(lp));
                                seeds.extend(self.pkg_targets.neighbors(pid as usize));
                                self.seed_pkg_build_file_deps(lp, &mut seeds);
                            }
                            seeds.extend(self.dir_listing_targets.neighbors(di));
                        }
                        if has_include_roots {
                            seeds.extend(self.dir_include_targets.neighbors(di));
                        }
                    }
                    if stop_listing_pkg == Some(dir) {
                        inside_pkg = false;
                    }
                    if dir.is_empty() {
                        break;
                    }
                    cur = dir;
                }
                if !has_listing_deps
                    && !is_build_file(p)
                    && let Some(pid) = self.containing_pkg_id(p)
                {
                    let pkg = &self.packages[pid as usize];
                    wildcards.insert(pkg_wildcard(pkg));
                    seeds.extend(self.pkg_targets.neighbors(pid as usize));
                    self.seed_pkg_build_file_deps(pkg, &mut seeds);
                }
                // P0-10: Without FEAT_INCLUDE_ROOTS, conservatively seed discovering targets.
                if !has_include_roots {
                    for (i, t) in self.targets.iter().enumerate() {
                        if (t.flags & TGR1_TARGET_DISCOVERS_INPUTS) != 0 {
                            seeds.insert(i as u32);
                        }
                    }
                }
            }
        }

        // Wildcard guard for `diff` at HEAD checkout (I5). In `base_sha_mq_mode`, `pkg_targets`
        // already seeded every existing manual suite member while `wildcards` covers new targets.
        if !wildcards.is_empty()
            && !req.base_sha_mq_mode
            && (!req.include_suites.is_empty() || req.needs_exact_patterns)
        {
            return fb(
                "wildcards with exact filtering / suites / --include-manual require Bazel".into(),
            );
        }

        let mut reached = self.bfs_targets(&seeds, dirty_targets.as_ref());
        self.expand_barrier_suites(&mut reached);

        Skr1RawOutcome::Resolved {
            raw_target_ids: reached,
            wildcards,
            full_rebuild: false,
            widened_actions: dirty_targets.as_ref().map_or(0, FxHashSet::len),
        }
    }

    /// P0.1: Seeds enriched package BUILD `file_dep_targets` so cross-package consumers of
    /// zero-action forwarding rules (`filegroup`/`alias`/header-only `cc_library`) are never lost.
    fn seed_pkg_build_file_deps(&self, pkg: &str, seeds: &mut BTreeSet<u32>) {
        for base in ["BUILD.bazel", "BUILD"] {
            let bp = if pkg.is_empty() {
                base.to_string()
            } else {
                format!("{pkg}/{base}")
            };
            if let Some(fi) = Self::find_sorted(&self.file_dep_paths, &bp) {
                seeds.extend(self.file_dep_targets.neighbors(fi));
            }
        }
    }

    /// Serializes `TGR1` to uncompressed little-endian bytes with CRC32 over `header[0..12] || payload`.
    pub fn to_bytes<'a>(&'a self) -> Vec<u8> {
        let mut strings: Vec<&'a str> = Vec::new();
        let mut str_map: FxHashMap<&'a str, u32> = FxHashMap::default();
        let mut intern = |s: &'a str| -> u32 {
            if let Some(&id) = str_map.get(s) {
                id
            } else {
                let id = strings.len() as u32;
                strings.push(s);
                str_map.insert(s, id);
                id
            }
        };

        let pkg_sids: Vec<u32> = self.packages.iter().map(|s| intern(s)).collect();
        let mut tgt_lbl_sids = Vec::with_capacity(self.targets.len());
        let mut tgt_rc_sids = Vec::with_capacity(self.targets.len());
        let mut tgt_tag_adj = Vec::with_capacity(self.targets.len());
        for t in &self.targets {
            tgt_lbl_sids.push(intern(&t.label));
            tgt_rc_sids.push(intern(&t.rule_class));
            tgt_tag_adj.push(t.tags.iter().map(|tag| intern(tag)).collect::<Vec<u32>>());
        }
        let tgt_tags_csr = Csr::from_adj(&tgt_tag_adj);

        let file_sids: Vec<u32> = self.file_paths.iter().map(|s| intern(s)).collect();
        let pruned_file_sids: Vec<u32> = self.pruned_file_paths.iter().map(|s| intern(s)).collect();
        let fd_sids: Vec<u32> = self.file_dep_paths.iter().map(|s| intern(s)).collect();
        let dir_sids: Vec<u32> = self.dir_paths.iter().map(|s| intern(s)).collect();
        let er_sids: Vec<u32> = self.ext_repo_names.iter().map(|s| intern(s)).collect();

        let mut payload = Vec::with_capacity(64 * 1024);
        write_u64(&mut payload, self.created_at_secs);
        write_lp_str(&mut payload, &self.baseline_sha);
        write_lp_str(&mut payload, &self.flags_hash);

        write_u32(&mut payload, strings.len() as u32);
        for s in &strings {
            write_lp_str(&mut payload, s);
        }
        write_u32_slice(&mut payload, &pkg_sids);

        write_u32(&mut payload, self.targets.len() as u32);
        for (i, t) in self.targets.iter().enumerate() {
            write_u32(&mut payload, tgt_lbl_sids[i]);
            write_u32(&mut payload, t.pkg_id);
            write_u32(&mut payload, tgt_rc_sids[i]);
            write_u32(&mut payload, t.flags);
        }
        write_csr(&mut payload, &tgt_tags_csr);
        write_csr(&mut payload, &self.suite_members);
        write_csr(&mut payload, &self.target_rdeps);
        write_csr(&mut payload, &self.pruned_rdeps);

        write_u32_slice(&mut payload, &file_sids);
        write_csr(&mut payload, &self.file_targets);

        write_u32_slice(&mut payload, &pruned_file_sids);
        write_csr(&mut payload, &self.pruned_file_targets);

        write_u32_slice(&mut payload, &fd_sids);
        write_csr(&mut payload, &self.file_dep_pkgs);
        write_csr(&mut payload, &self.file_dep_targets);

        write_u32_slice(&mut payload, &dir_sids);
        write_csr(&mut payload, &self.dir_listing_pkgs);
        write_csr(&mut payload, &self.dir_listing_targets);
        write_csr(&mut payload, &self.dir_include_targets);
        write_csr(&mut payload, &self.dir_tree_targets);

        write_u32_slice(&mut payload, &er_sids);
        write_csr(&mut payload, &self.ext_repo_targets);

        let mut out = Vec::with_capacity(16 + payload.len());
        out.extend_from_slice(TGR1_MAGIC);
        write_u32(&mut out, TGR1_VERSION);
        write_u32(&mut out, self.feature_flags);
        let crc = crc32_ieee_two_part(&out[0..12], &payload);
        write_u32(&mut out, crc);
        out.extend_from_slice(&payload);
        out
    }

    /// Decodes and strictly validates `TGR1` bytes (raw or zstd-compressed).
    pub fn from_bytes(raw: &[u8]) -> Result<Self> {
        let owned;
        let data: &[u8] = if raw.len() >= 4 && raw[..4] == ZSTD_MAGIC {
            let dec = zstd::Decoder::new(raw)?;
            let mut limited = dec.take(MAX_TGR1_DECOMPRESSED_BYTES + 1);
            let mut buf = Vec::new();
            limited.read_to_end(&mut buf)?;
            if (buf.len() as u64) > MAX_TGR1_DECOMPRESSED_BYTES {
                bail!("TGR1 decompressed payload exceeds {MAX_TGR1_DECOMPRESSED_BYTES} byte cap");
            }
            owned = buf;
            &owned
        } else {
            if (raw.len() as u64) > MAX_TGR1_DECOMPRESSED_BYTES {
                bail!("TGR1 raw payload exceeds {MAX_TGR1_DECOMPRESSED_BYTES} byte cap");
            }
            raw
        };

        if data.len() < 16 {
            bail!("TGR1 truncated header ({} bytes)", data.len());
        }
        if &data[0..4] != TGR1_MAGIC {
            bail!("TGR1 bad magic: {:?}", &data[0..4]);
        }
        let version = u32::from_le_bytes(data[4..8].try_into().unwrap());
        if version != TGR1_VERSION {
            bail!("TGR1 unsupported version {version} (expected {TGR1_VERSION})");
        }
        let feature_flags = u32::from_le_bytes(data[8..12].try_into().unwrap());
        if (feature_flags & !TGR1_KNOWN_FEATURES) != 0 {
            bail!("TGR1 unknown feature flags: 0x{feature_flags:08x}");
        }
        let stored_crc = u32::from_le_bytes(data[12..16].try_into().unwrap());
        let payload = &data[16..];
        let actual_crc = crc32_ieee_two_part(&data[0..12], payload);
        if stored_crc != actual_crc {
            bail!("TGR1 CRC32 mismatch: stored=0x{stored_crc:08x}, actual=0x{actual_crc:08x}");
        }

        let mut cur = Cursor::new(payload);
        let created_at_secs = cur.read_u64()?;
        let baseline_sha = cur.read_lp_str()?;
        let flags_hash = cur.read_lp_str()?;

        let str_count = cur.read_checked_count("strings", 4)?;
        let mut strings = Vec::with_capacity(str_count);
        for _ in 0..str_count {
            strings.push(cur.read_lp_str()?);
        }
        let resolve = |sid: u32, what: &str| -> Result<String> {
            strings
                .get(sid as usize)
                .cloned()
                .ok_or_else(|| anyhow::anyhow!("TGR1 {what} sid {sid} >= {}", strings.len()))
        };

        let pkg_sids = cur.read_u32_vec("packages")?;
        let mut packages = Vec::with_capacity(pkg_sids.len());
        for s in pkg_sids {
            packages.push(resolve(s, "package")?);
        }
        validate_utf8_strictly_sorted("packages", &packages)?;

        let tgt_count = cur.read_checked_count("targets", 16)?;
        let mut raw_tgts = Vec::with_capacity(tgt_count);
        for _ in 0..tgt_count {
            let lbl_sid = cur.read_u32()?;
            let pkg_id = cur.read_u32()?;
            let rc_sid = cur.read_u32()?;
            let flags = cur.read_u32()?;
            if (pkg_id as usize) >= packages.len() {
                bail!("TGR1 target pkg_id {pkg_id} >= {}", packages.len());
            }
            if (flags & !TGR1_KNOWN_TARGET_FLAGS) != 0 {
                bail!("TGR1 unknown target flag bits: 0x{flags:08x}");
            }
            raw_tgts.push((lbl_sid, pkg_id, rc_sid, flags));
        }
        let tgt_tags_csr = read_csr(&mut cur, "target_tags", tgt_count, strings.len())?;
        let suite_members = read_csr(&mut cur, "suite_members", tgt_count, tgt_count)?;
        let target_rdeps = read_csr(&mut cur, "target_rdeps", tgt_count, tgt_count)?;
        let pruned_rdeps = read_csr(&mut cur, "pruned_rdeps", tgt_count, tgt_count)?;

        let mut targets = Vec::with_capacity(tgt_count);
        let mut seen_labels = FxHashSet::with_capacity_and_hasher(tgt_count, Default::default());
        for (i, (lbl_sid, pkg_id, rc_sid, flags)) in raw_tgts.into_iter().enumerate() {
            let label = resolve(lbl_sid, "target_label")?;
            if !seen_labels.insert(label.clone()) {
                bail!("TGR1 duplicate target label: `{label}`");
            }
            let rule_class = resolve(rc_sid, "rule_class")?;
            let mut tags = Vec::new();
            for &tsid in tgt_tags_csr.neighbors(i) {
                tags.push(resolve(tsid, "tag")?);
            }
            targets.push(Tgr1Target {
                label,
                pkg_id,
                rule_class,
                flags,
                tags,
            });
        }

        let file_paths = read_sorted_keys(&mut cur, "files", &strings)?;
        let file_targets = read_csr(&mut cur, "file_targets", file_paths.len(), tgt_count)?;

        let pruned_file_paths = read_sorted_keys(&mut cur, "pruned_files", &strings)?;
        let pruned_file_targets = read_csr(
            &mut cur,
            "pruned_file_targets",
            pruned_file_paths.len(),
            tgt_count,
        )?;

        let file_dep_paths = read_sorted_keys(&mut cur, "file_deps", &strings)?;
        let file_dep_pkgs = read_csr(
            &mut cur,
            "file_dep_pkgs",
            file_dep_paths.len(),
            packages.len(),
        )?;
        let file_dep_targets = read_csr(
            &mut cur,
            "file_dep_targets",
            file_dep_paths.len(),
            tgt_count,
        )?;

        let dir_paths = read_sorted_keys(&mut cur, "dir_deps", &strings)?;
        let dir_listing_pkgs = read_csr(
            &mut cur,
            "dir_listing_pkgs",
            dir_paths.len(),
            packages.len(),
        )?;
        let dir_listing_targets =
            read_csr(&mut cur, "dir_listing_targets", dir_paths.len(), tgt_count)?;
        let dir_include_targets =
            read_csr(&mut cur, "dir_include_targets", dir_paths.len(), tgt_count)?;
        let dir_tree_targets = read_csr(&mut cur, "dir_tree_targets", dir_paths.len(), tgt_count)?;

        let ext_repo_names = read_sorted_keys(&mut cur, "ext_repos", &strings)?;
        let ext_repo_targets = read_csr(
            &mut cur,
            "ext_repo_targets",
            ext_repo_names.len(),
            tgt_count,
        )?;

        if cur.remaining() != 0 {
            bail!(
                "TGR1 payload has {} trailing bytes after final section",
                cur.remaining()
            );
        }

        let mut idx = Self {
            feature_flags,
            created_at_secs,
            baseline_sha,
            flags_hash,
            packages,
            targets,
            suite_members,
            target_rdeps,
            pruned_rdeps,
            file_paths,
            file_targets,
            pruned_file_paths,
            pruned_file_targets,
            file_dep_paths,
            file_dep_pkgs,
            file_dep_targets,
            dir_paths,
            dir_listing_pkgs,
            dir_listing_targets,
            dir_include_targets,
            dir_tree_targets,
            ext_repo_names,
            ext_repo_targets,
            pkg_targets: Csr::default(),
            member_to_suites: Csr::default(),
            label_to_target: FxHashMap::default(),
        };
        idx.rebuild_derived();
        Ok(idx)
    }

    /// Losslessly compiles an `SKR1` index into a collapsed `TGR1` target reverse graph,
    /// contracting all eliminated non-main-repo targets across every seed & edge (P0-3) and
    /// preserving pruned generated-artifact edges in `pruned_rdeps` (P0-1).
    pub fn from_skr1(skr1: &Skr1Index) -> Self {
        let num_old = skr1.targets.len();

        // 1. Identify retained main-repo targets and UTF-8-sorted packages.
        let mut pkg_set: BTreeSet<String> = skr1.packages.iter().cloned().collect();
        if pkg_set.is_empty() && !skr1.targets.is_empty() {
            pkg_set.insert(String::new());
        }
        let packages: Vec<String> = pkg_set.into_iter().collect();
        let pkg_to_new: FxHashMap<&str, u32> = packages
            .iter()
            .enumerate()
            .map(|(i, p)| (p.as_str(), i as u32))
            .collect();
        let old_pkg_to_new: Vec<u32> = skr1
            .packages
            .iter()
            .map(|p| *pkg_to_new.get(p.as_str()).unwrap_or(&0))
            .collect();

        let mut old_to_new: Vec<Option<u32>> = vec![None; num_old];
        let mut targets: Vec<Tgr1Target> = Vec::new();
        let mut lbl_to_new: FxHashMap<&str, u32> = FxHashMap::default();
        for (old_id, t) in skr1.targets.iter().enumerate() {
            if !t.label.starts_with("//") {
                continue;
            }
            let new_id = targets.len() as u32;
            old_to_new[old_id] = Some(new_id);
            lbl_to_new.insert(t.label.as_str(), new_id);
            let mut flags = 0u32;
            if (t.flags & TARGET_IS_TEST) != 0 {
                flags |= TGR1_TARGET_IS_TEST;
            }
            if (t.flags & TARGET_IS_MANUAL) != 0 {
                flags |= TGR1_TARGET_IS_MANUAL;
            }
            if (t.flags & TARGET_IS_MQ_BARRIER) != 0 {
                flags |= TGR1_TARGET_IS_MQ_BARRIER;
            }
            if (t.flags & TARGET_IS_MQ_ALWAYS_VERIFY) != 0 {
                flags |= TGR1_TARGET_IS_MQ_ALWAYS_VERIFY;
            }
            if (t.flags & TARGET_IS_MQ_IGNORE_AFFECTED) != 0 {
                flags |= TGR1_TARGET_IS_MQ_IGNORE_AFFECTED;
            }
            if (t.flags & TARGET_IS_TEST_SUITE) != 0 || t.rule_class == "test_suite" {
                flags |= TGR1_TARGET_IS_TEST_SUITE;
            }
            let clean_tags: Vec<String> = t
                .tags
                .iter()
                .filter(|tag| !tag.starts_with("skr1:suite="))
                .cloned()
                .collect();
            let new_pkg = old_pkg_to_new.get(t.pkg_id as usize).copied().unwrap_or(0);
            targets.push(Tgr1Target {
                label: t.label.clone(),
                pkg_id: new_pkg,
                rule_class: t.rule_class.clone(),
                flags,
                tags: clean_tags,
            });
        }
        let num_new = targets.len();

        // Mark `TGR1_TARGET_DISCOVERS_INPUTS` from actions (also track eliminated discovering
        // targets so step 5 propagates the flag to their contracted retained main targets).
        let mut all_discovers_covered = true;
        let mut old_discovers_tids: Vec<u32> = Vec::new();
        for (aid, act) in skr1.actions.iter().enumerate() {
            if act.discovers_inputs {
                if let Some(new_id) = old_to_new.get(act.target_id as usize).copied().flatten() {
                    targets[new_id as usize].flags |= TGR1_TARGET_DISCOVERS_INPUTS;
                } else if (act.target_id as usize) < num_old {
                    old_discovers_tids.push(act.target_id);
                }
                if (skr1.feature_flags & FEAT_DECLARED_OVERLAY) == 0
                    || (!skr1.declared_depset_to_actions.edges.is_empty()
                        && !skr1.declared_covered_actions.contains(&(aid as u32)))
                {
                    all_discovers_covered = false;
                }
            }
        }
        old_discovers_tids.sort_unstable();
        old_discovers_tids.dedup();

        // 2. Build direct suite_members CSR from `skr1:suite=<suite>` annotations (S4).
        let mut suite_adj: Vec<Vec<u32>> = vec![Vec::new(); num_new];
        for (old_id, t) in skr1.targets.iter().enumerate() {
            let Some(member_new) = old_to_new[old_id] else {
                continue;
            };
            for tag in &t.tags {
                if let Some(suite_lbl) = tag.strip_prefix("skr1:suite=")
                    && let Some(&suite_new) = lbl_to_new.get(suite_lbl)
                {
                    suite_adj[suite_new as usize].push(member_new);
                }
            }
        }
        for row in &mut suite_adj {
            row.sort_unstable();
            row.dedup();
        }

        // 3. Propagate DepSetOfFiles -> old target IDs (active and pruned separately) in O(V + E).
        let num_ds = skr1.dep_set_count as usize;
        let mut ds_active_tids: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
        let mut ds_pruned_tids: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
        let mut ds_in_deg = vec![0u32; num_ds];
        let mut ds_children: Vec<Vec<u32>> = vec![Vec::new(); num_ds];
        for child in 0..num_ds {
            for &parent in skr1.depset_to_parents.neighbors(child) {
                if (parent as usize) < num_ds {
                    ds_children[parent as usize].push(child as u32);
                    ds_in_deg[child] += 1;
                }
            }
            for &aid in skr1.depset_to_actions.neighbors(child) {
                if let Some(act) = skr1.actions.get(aid as usize) {
                    ds_active_tids[child].push(act.target_id);
                }
            }
            for &aid in skr1.declared_depset_to_actions.neighbors(child) {
                if let Some(act) = skr1.actions.get(aid as usize) {
                    ds_pruned_tids[child].push(act.target_id);
                }
            }
            ds_active_tids[child].sort_unstable();
            ds_active_tids[child].dedup();
            ds_pruned_tids[child].sort_unstable();
            ds_pruned_tids[child].dedup();
        }
        // Top-down propagation along `parent -> child` so each depset inherits all parent action owners.
        let mut q = VecDeque::new();
        for (ds, &deg) in ds_in_deg.iter().enumerate() {
            if deg == 0 {
                q.push_back(ds);
            }
        }
        while let Some(parent) = q.pop_front() {
            let p_act = ds_active_tids[parent].clone();
            let p_pru = ds_pruned_tids[parent].clone();
            for &child_u32 in &ds_children[parent] {
                let child = child_u32 as usize;
                if !p_act.is_empty() {
                    ds_active_tids[child].extend_from_slice(&p_act);
                }
                if !p_pru.is_empty() {
                    ds_pruned_tids[child].extend_from_slice(&p_pru);
                }
                ds_in_deg[child] -= 1;
                if ds_in_deg[child] == 0 {
                    ds_active_tids[child].sort_unstable();
                    ds_active_tids[child].dedup();
                    ds_pruned_tids[child].sort_unstable();
                    ds_pruned_tids[child].dedup();
                    q.push_back(child);
                }
            }
        }
        // Fallback least-fixed-point propagation when `depset_to_parents` contains a cycle
        // (Kahn leaves cyclic/downstream depsets with `ds_in_deg > 0`; without this, their
        // parent action owners would be silently dropped and violate `SKR1 ⊆ TGR1`).
        let cyclic_nodes: Vec<usize> = ds_in_deg
            .iter()
            .enumerate()
            .filter_map(|(ds, &deg)| (deg > 0).then_some(ds))
            .collect();
        if !cyclic_nodes.is_empty() {
            for &ds in &cyclic_nodes {
                ds_active_tids[ds].sort_unstable();
                ds_active_tids[ds].dedup();
                ds_pruned_tids[ds].sort_unstable();
                ds_pruned_tids[ds].dedup();
            }
            let mut changed = true;
            while changed {
                changed = false;
                for &parent in &cyclic_nodes {
                    if ds_active_tids[parent].is_empty() && ds_pruned_tids[parent].is_empty() {
                        continue;
                    }
                    let p_act = ds_active_tids[parent].clone();
                    let p_pru = ds_pruned_tids[parent].clone();
                    for &child_u32 in &ds_children[parent] {
                        let child = child_u32 as usize;
                        let old_a = ds_active_tids[child].len();
                        let old_p = ds_pruned_tids[child].len();
                        if !p_act.is_empty() {
                            ds_active_tids[child].extend_from_slice(&p_act);
                            ds_active_tids[child].sort_unstable();
                            ds_active_tids[child].dedup();
                        }
                        if !p_pru.is_empty() {
                            ds_pruned_tids[child].extend_from_slice(&p_pru);
                            ds_pruned_tids[child].sort_unstable();
                            ds_pruned_tids[child].dedup();
                        }
                        if ds_active_tids[child].len() != old_a
                            || ds_pruned_tids[child].len() != old_p
                        {
                            changed = true;
                        }
                    }
                }
            }
        }

        // 4. Build old-target-level active & pruned edges + artifact producer map.
        let mut art_producers: Vec<Vec<u32>> = vec![Vec::new(); skr1.artifacts.len()];
        for (aid, act) in skr1.actions.iter().enumerate() {
            for &out_art in skr1.action_outputs.neighbors(aid) {
                if (out_art as usize) < art_producers.len() {
                    art_producers[out_art as usize].push(act.target_id);
                }
            }
        }
        for row in &mut art_producers {
            row.sort_unstable();
            row.dedup();
        }

        let mut old_active_rdeps: Vec<Vec<u32>> = vec![Vec::new(); num_old];
        let mut old_pruned_rdeps: Vec<Vec<u32>> = vec![Vec::new(); num_old];
        let mut raw_file_active: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut raw_file_pruned: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut raw_tree_active: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();

        for (art_id, art) in skr1.artifacts.iter().enumerate() {
            let mut act_consumers = BTreeSet::new();
            let mut pru_consumers = BTreeSet::new();
            for &ds in skr1.art_to_depsets.neighbors(art_id) {
                if (ds as usize) < num_ds {
                    act_consumers.extend(&ds_active_tids[ds as usize]);
                    pru_consumers.extend(&ds_pruned_tids[ds as usize]);
                }
            }
            if !art_producers[art_id].is_empty() {
                for &prod in &art_producers[art_id] {
                    for &cons in &act_consumers {
                        if cons != prod {
                            old_active_rdeps[prod as usize].push(cons);
                        }
                    }
                    for &cons in &pru_consumers {
                        if cons != prod && !act_consumers.contains(&cons) {
                            old_pruned_rdeps[prod as usize].push(cons);
                        }
                    }
                }
            }
            if !art.path.is_empty() {
                if art.is_tree {
                    let norm = art.path.trim_end_matches('/').to_string();
                    // P0.7: Fold both active and pruned tree consumers so contraction is a
                    // sound superset of SKR1 under stale drift without extra CSR bloat.
                    if !act_consumers.is_empty() || !pru_consumers.is_empty() {
                        let e = raw_tree_active.entry(norm).or_default();
                        e.extend(&act_consumers);
                        e.extend(&pru_consumers);
                    }
                } else {
                    if !act_consumers.is_empty() {
                        raw_file_active
                            .entry(art.path.clone())
                            .or_default()
                            .extend(&act_consumers);
                    }
                    if !pru_consumers.is_empty() {
                        raw_file_pruned
                            .entry(art.path.clone())
                            .or_default()
                            .extend(pru_consumers.difference(&act_consumers).copied());
                    }
                }
            }
        }
        for row in &mut old_active_rdeps {
            row.sort_unstable();
            row.dedup();
        }
        for row in &mut old_pruned_rdeps {
            row.sort_unstable();
            row.dedup();
        }

        // 5. P0-3: Contract eliminated non-main targets to their first retained main-repo successors.
        let contract_old_to_new = |old_tid: u32, allow_pruned: bool| -> (Vec<u32>, Vec<u32>) {
            if let Some(nid) = old_to_new[old_tid as usize] {
                return (vec![nid], Vec::new());
            }
            let mut ret_active = BTreeSet::new();
            let mut ret_pruned = BTreeSet::new();
            let mut seen_a = FxHashSet::default();
            let mut q_a = VecDeque::new();
            seen_a.insert(old_tid);
            q_a.push_back(old_tid);
            while let Some(u) = q_a.pop_front() {
                for &v in &old_active_rdeps[u as usize] {
                    if let Some(nid) = old_to_new[v as usize] {
                        ret_active.insert(nid);
                    } else if seen_a.insert(v) {
                        q_a.push_back(v);
                    }
                }
            }
            if allow_pruned {
                let mut seen_p = FxHashSet::default();
                let mut q_p = VecDeque::new();
                seen_p.insert(old_tid);
                q_p.push_back(old_tid);
                while let Some(u) = q_p.pop_front() {
                    for &v in old_active_rdeps[u as usize]
                        .iter()
                        .chain(old_pruned_rdeps[u as usize].iter())
                    {
                        if let Some(nid) = old_to_new[v as usize] {
                            if !ret_active.contains(&nid) {
                                ret_pruned.insert(nid);
                            }
                        } else if seen_p.insert(v) {
                            q_p.push_back(v);
                        }
                    }
                }
            }
            (
                ret_active.into_iter().collect(),
                ret_pruned.into_iter().collect(),
            )
        };

        // Propagate `TGR1_TARGET_DISCOVERS_INPUTS` across eliminated external/non-main targets
        // so stale-drift uncovered-overlay guards and `!has_include_roots` seeding stay sound.
        for old_tid in old_discovers_tids {
            let (ra, rp) = contract_old_to_new(old_tid, true);
            for nid in ra.into_iter().chain(rp) {
                targets[nid as usize].flags |= TGR1_TARGET_DISCOVERS_INPUTS;
            }
        }

        let mut target_rdeps_adj: Vec<Vec<u32>> = vec![Vec::new(); num_new];
        let mut pruned_rdeps_adj: Vec<Vec<u32>> = vec![Vec::new(); num_new];
        for old_u in 0..num_old {
            let Some(new_u) = old_to_new[old_u] else {
                continue;
            };
            for &old_v in &old_active_rdeps[old_u] {
                let (ra, rp) = contract_old_to_new(old_v, true);
                for r in ra {
                    if r != new_u {
                        target_rdeps_adj[new_u as usize].push(r);
                    }
                }
                for r in rp {
                    if r != new_u {
                        pruned_rdeps_adj[new_u as usize].push(r);
                    }
                }
            }
            for &old_v in &old_pruned_rdeps[old_u] {
                let (ra, rp) = contract_old_to_new(old_v, true);
                for r in ra.into_iter().chain(rp) {
                    if r != new_u {
                        pruned_rdeps_adj[new_u as usize].push(r);
                    }
                }
            }
        }
        for (u, row) in target_rdeps_adj.iter_mut().enumerate() {
            row.sort_unstable();
            row.dedup();
            let active_set: FxHashSet<u32> = row.iter().copied().collect();
            let p_row = &mut pruned_rdeps_adj[u];
            p_row.retain(|x| !active_set.contains(x));
            p_row.sort_unstable();
            p_row.dedup();
        }

        // 6. Contract all leaf seed maps into UTF-8 strictly sorted tables.
        let mut files_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        let mut pruned_files_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (path, old_set) in raw_file_active {
            for old_t in old_set {
                let (ra, rp) = contract_old_to_new(old_t, true);
                if !ra.is_empty() {
                    files_map.entry(path.clone()).or_default().extend(ra);
                }
                if !rp.is_empty() {
                    pruned_files_map.entry(path.clone()).or_default().extend(rp);
                }
            }
        }
        for (path, old_set) in raw_file_pruned {
            for old_t in old_set {
                let (ra, rp) = contract_old_to_new(old_t, true);
                let all: Vec<u32> = ra.into_iter().chain(rp).collect();
                if !all.is_empty() {
                    pruned_files_map
                        .entry(path.clone())
                        .or_default()
                        .extend(all);
                }
            }
        }
        pruned_files_map.retain(|p, set| {
            if let Some(active) = files_map.get(p) {
                set.retain(|t| !active.contains(t));
            }
            !set.is_empty()
        });

        let mut file_deps_map: BTreeMap<String, (BTreeSet<u32>, BTreeSet<u32>)> = BTreeMap::new();
        for (i, path) in skr1.file_dep_paths.iter().enumerate() {
            let entry = file_deps_map.entry(path.clone()).or_default();
            for &op in skr1.file_dep_pkgs.neighbors(i) {
                if let Some(&np) = old_pkg_to_new.get(op as usize) {
                    entry.0.insert(np);
                }
            }
            for &ot in skr1.file_dep_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot, true);
                for r in ra.into_iter().chain(rp) {
                    // Lossless dedup: `eval_raw` already seeds every target in `entry.0` via `pkg_targets`.
                    if !entry.0.contains(&targets[r as usize].pkg_id) {
                        entry.1.insert(r);
                    }
                }
            }
        }

        let mut dirs_map: BTreeMap<
            String,
            (BTreeSet<u32>, BTreeSet<u32>, BTreeSet<u32>, BTreeSet<u32>),
        > = BTreeMap::new();
        for (i, dir) in skr1.listing_dir_paths.iter().enumerate() {
            let norm = dir.trim_end_matches('/').to_string();
            let e = dirs_map.entry(norm).or_default();
            for &op in skr1.listing_dir_pkgs.neighbors(i) {
                if let Some(&np) = old_pkg_to_new.get(op as usize) {
                    e.0.insert(np);
                }
            }
            for &ot in skr1.listing_dir_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot, true);
                for r in ra.into_iter().chain(rp) {
                    if !e.0.contains(&targets[r as usize].pkg_id) {
                        e.1.insert(r);
                    }
                }
            }
        }
        for (i, dir) in skr1.include_root_dirs.iter().enumerate() {
            let norm = dir.trim_end_matches('/').to_string();
            let e = dirs_map.entry(norm).or_default();
            for &ot in skr1.include_root_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot, true);
                e.2.extend(ra.into_iter().chain(rp));
            }
        }
        for (dir, old_set) in raw_tree_active {
            let e = dirs_map.entry(dir).or_default();
            for ot in old_set {
                let (ra, rp) = contract_old_to_new(ot, true);
                e.3.extend(ra.into_iter().chain(rp));
            }
        }

        let mut ext_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (i, repo) in skr1.ext_repo_names.iter().enumerate() {
            let e = ext_map.entry(repo.clone()).or_default();
            for &ot in skr1.ext_repo_targets.neighbors(i) {
                let (ra, rp) = contract_old_to_new(ot, true);
                e.extend(ra.into_iter().chain(rp));
            }
        }

        // Convert BTreeMaps into parallel sorted Vecs + CSRs.
        let (file_paths, file_targets) = map_to_csr(files_map);
        let (pruned_file_paths, pruned_file_targets) = map_to_csr(pruned_files_map);

        let mut file_dep_paths = Vec::with_capacity(file_deps_map.len());
        let mut fd_pkgs_adj = Vec::with_capacity(file_deps_map.len());
        let mut fd_tgts_adj = Vec::with_capacity(file_deps_map.len());
        for (p, (ps, ts)) in file_deps_map {
            file_dep_paths.push(p);
            fd_pkgs_adj.push(ps.into_iter().collect());
            fd_tgts_adj.push(ts.into_iter().collect());
        }

        let mut dir_paths = Vec::with_capacity(dirs_map.len());
        let mut d_lp = Vec::with_capacity(dirs_map.len());
        let mut d_lt = Vec::with_capacity(dirs_map.len());
        let mut d_it = Vec::with_capacity(dirs_map.len());
        let mut d_tt = Vec::with_capacity(dirs_map.len());
        for (d, (lp, lt, it, tt)) in dirs_map {
            dir_paths.push(d);
            d_lp.push(lp.into_iter().collect());
            d_lt.push(lt.into_iter().collect());
            d_it.push(it.into_iter().collect());
            d_tt.push(tt.into_iter().collect());
        }

        let (ext_repo_names, ext_repo_targets) = map_to_csr(ext_map);

        let mut feature_flags = 0u32;
        if (skr1.feature_flags & FEAT_FILE_DEPS) != 0 {
            feature_flags |= TGR1_FEAT_FILE_DEPS;
        }
        if (skr1.feature_flags & FEAT_LISTING_DEPS) != 0 {
            feature_flags |= TGR1_FEAT_LISTING_DEPS;
        }
        if (skr1.feature_flags & FEAT_DECLARED_OVERLAY) != 0 && all_discovers_covered {
            feature_flags |= TGR1_FEAT_DECLARED_EXTRA;
        }
        if (skr1.feature_flags & FEAT_INCLUDE_ROOTS) != 0 {
            feature_flags |= TGR1_FEAT_INCLUDE_ROOTS;
        }
        if (skr1.feature_flags & FEAT_TARGET_META) != 0 {
            feature_flags |= TGR1_FEAT_TARGET_META;
        }
        if (skr1.feature_flags & FEAT_WORKSPACE_COMPLETE) != 0 {
            feature_flags |= TGR1_FEAT_WORKSPACE_COMPLETE;
        }

        let mut out = Self {
            feature_flags,
            created_at_secs: skr1.created_at_secs,
            baseline_sha: skr1.baseline_sha.clone(),
            flags_hash: skr1.flags_hash.clone(),
            packages,
            targets,
            suite_members: Csr::from_adj(&suite_adj),
            target_rdeps: Csr::from_adj(&target_rdeps_adj),
            pruned_rdeps: Csr::from_adj(&pruned_rdeps_adj),
            file_paths,
            file_targets,
            pruned_file_paths,
            pruned_file_targets,
            file_dep_paths,
            file_dep_pkgs: Csr::from_adj(&fd_pkgs_adj),
            file_dep_targets: Csr::from_adj(&fd_tgts_adj),
            dir_paths,
            dir_listing_pkgs: Csr::from_adj(&d_lp),
            dir_listing_targets: Csr::from_adj(&d_lt),
            dir_include_targets: Csr::from_adj(&d_it),
            dir_tree_targets: Csr::from_adj(&d_tt),
            ext_repo_names,
            ext_repo_targets,
            pkg_targets: Csr::default(),
            member_to_suites: Csr::default(),
            label_to_target: FxHashMap::default(),
        };
        out.rebuild_derived();
        out
    }
}

fn pkg_wildcard(pkg: &str) -> String {
    if pkg.is_empty() {
        "//:all".to_string()
    } else {
        format!("//{pkg}:all")
    }
}

fn map_to_csr(map: BTreeMap<String, BTreeSet<u32>>) -> (Vec<String>, Csr) {
    let mut keys = Vec::with_capacity(map.len());
    let mut adj = Vec::with_capacity(map.len());
    for (k, v) in map {
        keys.push(k);
        adj.push(v.into_iter().collect());
    }
    (keys, Csr::from_adj(&adj))
}

fn validate_utf8_strictly_sorted(name: &str, keys: &[String]) -> Result<()> {
    for w in keys.windows(2) {
        if w[0].as_bytes() >= w[1].as_bytes() {
            bail!(
                "TGR1 `{name}` not strictly UTF-8 sorted/unique: `{}` >= `{}`",
                w[0],
                w[1]
            );
        }
    }
    Ok(())
}

fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_lp_str(out: &mut Vec<u8>, s: &str) {
    write_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn write_u32_slice(out: &mut Vec<u8>, xs: &[u32]) {
    write_u32(out, xs.len() as u32);
    for &x in xs {
        write_u32(out, x);
    }
}

fn write_csr(out: &mut Vec<u8>, csr: &Csr) {
    write_u32(out, csr.offsets.len() as u32);
    for &o in &csr.offsets {
        write_u32(out, o);
    }
    write_u32(out, csr.edges.len() as u32);
    for &e in &csr.edges {
        write_u32(out, e);
    }
}

struct Cursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        if n > self.remaining() {
            bail!("TGR1 unexpected EOF at offset {} (need {n})", self.pos);
        }
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    fn read_u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn read_u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn read_checked_count(&mut self, section: &str, min_bytes: usize) -> Result<usize> {
        let n = self.read_u32()? as usize;
        if n > self.remaining() / min_bytes.max(1) {
            bail!("TGR1 `{section}` count {n} exceeds payload capacity");
        }
        Ok(n)
    }

    fn read_lp_str(&mut self) -> Result<String> {
        let n = self.read_u32()? as usize;
        let bytes = self.take(n)?;
        Ok(std::str::from_utf8(bytes)?.to_string())
    }

    fn read_u32_vec(&mut self, section: &str) -> Result<Vec<u32>> {
        let n = self.read_checked_count(section, 4)?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.read_u32()?);
        }
        Ok(out)
    }
}

fn read_csr(
    cur: &mut Cursor<'_>,
    name: &'static str,
    expected_rows: usize,
    max_edge: usize,
) -> Result<Csr> {
    let offsets = cur.read_u32_vec(name)?;
    let edges = cur.read_u32_vec(name)?;
    validate_csr(name, &offsets, &edges, expected_rows, max_edge).map_err(anyhow::Error::from)?;
    Ok(Csr { offsets, edges })
}

fn read_sorted_keys(cur: &mut Cursor<'_>, name: &str, strings: &[String]) -> Result<Vec<String>> {
    let sids = cur.read_u32_vec(name)?;
    let mut keys = Vec::with_capacity(sids.len());
    for sid in sids {
        let s = strings
            .get(sid as usize)
            .ok_or_else(|| anyhow::anyhow!("TGR1 `{name}` sid {sid} >= {}", strings.len()))?;
        keys.push(s.clone());
    }
    validate_utf8_strictly_sorted(name, &keys)?;
    Ok(keys)
}
