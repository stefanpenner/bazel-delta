//! `TGR1` — Collapsed Target Reverse Graph v1 (Pure TCB, `#![forbid(unsafe_code)]`, 0 I/O).
//!
//! Pure evaluator and semantic wire codec for `TGR1` target reverse graphs.
//! Offline contraction from `aquery`/`SKR1` lives outside the TCB in `src/index_build.rs`.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};
use std::io::Read;

use anyhow::{Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::merkle::csr_neighbors;
use crate::tcb::{
    CanonicalChange, ChangeKind, DriftInput, LockChange, Skr1RawOutcome, build_file_package,
    ext_repo_matches, is_build_file, is_bzl_file, is_root_global,
};
use crate::wire::{
    Csr, Cursor, crc32_ieee_two_part, read_csr, read_sorted_keys, validate_utf8_strictly_sorted,
    write_csr, write_lp_str, write_u32, write_u32_slice, write_u64,
};


pub const TGR1_MAGIC: &[u8; 4] = b"TGR1";
pub const TGR1_VERSION: u32 = 1;

pub const MAX_TGR1_DECOMPRESSED_BYTES: u64 = 256 * 1024 * 1024;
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

/// Unvalidated `TGR1` tables prior to passing through `Tgr1Index::admit`.
#[derive(Debug, Clone, Default)]
pub struct Tgr1IndexRaw {
    pub feature_flags: u32,
    pub created_at_secs: u64,
    pub baseline_sha: String,
    pub flags_hash: String,
    pub packages: Vec<String>,
    pub targets: Vec<Tgr1Target>,
    pub suite_members: Csr,
    pub target_rdeps: Csr,
    pub pruned_rdeps: Csr,
    pub file_paths: Vec<String>,
    pub file_targets: Csr,
    pub pruned_file_paths: Vec<String>,
    pub pruned_file_targets: Csr,
    pub file_dep_paths: Vec<String>,
    pub file_dep_pkgs: Csr,
    pub file_dep_targets: Csr,
    pub dir_paths: Vec<String>,
    pub dir_listing_pkgs: Csr,
    pub dir_listing_targets: Csr,
    pub dir_include_targets: Csr,
    pub dir_tree_targets: Csr,
    pub ext_repo_names: Vec<String>,
    pub ext_repo_targets: Csr,
}

/// Immutable, validated `TGR1` collapsed target reverse graph.
///
/// Construct exclusively via `Tgr1Index::admit` or `Tgr1Index::from_bytes` so structural
/// invariants and derived reverse maps (`pkg_targets`, `member_to_suites`, `label_to_target`)
/// cannot be corrupted post-admission.
#[derive(Debug, Clone, Default)]
pub struct Tgr1Index {
    feature_flags: u32,
    created_at_secs: u64,
    baseline_sha: String,
    flags_hash: String,
    packages: Vec<String>,
    targets: Vec<Tgr1Target>,
    suite_members: Csr,
    target_rdeps: Csr,
    pruned_rdeps: Csr,
    file_paths: Vec<String>,
    file_targets: Csr,
    pruned_file_paths: Vec<String>,
    pruned_file_targets: Csr,
    file_dep_paths: Vec<String>,
    file_dep_pkgs: Csr,
    file_dep_targets: Csr,
    dir_paths: Vec<String>,
    dir_listing_pkgs: Csr,
    dir_listing_targets: Csr,
    dir_include_targets: Csr,
    dir_tree_targets: Csr,
    ext_repo_names: Vec<String>,
    ext_repo_targets: Csr,
    pkg_targets: Csr,
    member_to_suites: Csr,
    label_to_target: FxHashMap<String, u32>,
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

/// Pure request for the allowlist index-reuse check (`index-skr1`, opt out via `--force-rebuild`).
pub struct Tgr1ReuseRequest<'a> {
    pub current_oid: &'a str,
    pub expected_flags_hash: &'a str,
    pub require_workspace_complete: bool,
    pub require_query_meta: bool,
    pub lockfile_proven: bool,
    pub drift: DriftInput<'a>,
    pub extra_full_globs: &'a [String],
}

/// Outcome of `Tgr1Index::check_allowlist_reuse`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tgr1ReuseDecision {
    /// Verified exact OID match (`baseline_sha == current_oid`) with compatible flags & features.
    ExactHit,
    /// Every drift change between `baseline_sha` and `current_oid` is a `Modified` leaf source
    /// already present in `file_paths` (outside globals, `BUILD`, `.bzl`, `file_dep_paths`, and
    /// `MODULE.bazel.lock` recorded inputs). Safe to keep the existing index without mutating
    /// `baseline_sha`.
    AllowlistSkip { modified_files: usize },
    /// Unsafe or incompatible to reuse; caller must run Bazel and rebuild the index.
    Rebuild(String),
}

impl Tgr1Index {
    /// Single admission boundary: validates feature/target flags, strict UTF-8 key ordering,
    /// cross-table CSR bounds, and unique target labels, then derives reverse lookup maps.
    pub fn admit(raw: Tgr1IndexRaw) -> Result<Self> {
        if (raw.feature_flags & !TGR1_KNOWN_FEATURES) != 0 {
            bail!(
                "TGR1 has unknown reserved feature bits: 0x{:x}",
                raw.feature_flags & !TGR1_KNOWN_FEATURES
            );
        }
        validate_utf8_strictly_sorted("TGR1", "packages", &raw.packages)?;
        validate_utf8_strictly_sorted("TGR1", "files", &raw.file_paths)?;
        validate_utf8_strictly_sorted("TGR1", "pruned_files", &raw.pruned_file_paths)?;
        validate_utf8_strictly_sorted("TGR1", "file_deps", &raw.file_dep_paths)?;
        validate_utf8_strictly_sorted("TGR1", "dir_deps", &raw.dir_paths)?;
        validate_utf8_strictly_sorted("TGR1", "ext_repos", &raw.ext_repo_names)?;

        let pkg_count = raw.packages.len();
        let tgt_count = raw.targets.len();
        if tgt_count > 0 && pkg_count == 0 {
            bail!("TGR1 has {tgt_count} targets but 0 packages");
        }
        for (i, t) in raw.targets.iter().enumerate() {
            if (t.pkg_id as usize) >= pkg_count {
                bail!("TGR1 target[{i}] pkg_id {} >= {pkg_count}", t.pkg_id);
            }
            if (t.flags & !TGR1_KNOWN_TARGET_FLAGS) != 0 {
                bail!(
                    "TGR1 target[{i}] has unknown reserved flags 0x{:x}",
                    t.flags & !TGR1_KNOWN_TARGET_FLAGS
                );
            }
        }
        raw.suite_members.validate("suite_members", tgt_count, tgt_count)?;
        raw.target_rdeps.validate("target_rdeps", tgt_count, tgt_count)?;
        raw.pruned_rdeps.validate("pruned_rdeps", tgt_count, tgt_count)?;
        raw.file_targets.validate("file_targets", raw.file_paths.len(), tgt_count)?;
        raw.pruned_file_targets
            .validate("pruned_file_targets", raw.pruned_file_paths.len(), tgt_count)?;
        raw.file_dep_pkgs.validate("file_dep_pkgs", raw.file_dep_paths.len(), pkg_count)?;
        raw.file_dep_targets
            .validate("file_dep_targets", raw.file_dep_paths.len(), tgt_count)?;
        raw.dir_listing_pkgs.validate("dir_listing_pkgs", raw.dir_paths.len(), pkg_count)?;
        raw.dir_listing_targets
            .validate("dir_listing_targets", raw.dir_paths.len(), tgt_count)?;
        raw.dir_include_targets
            .validate("dir_include_targets", raw.dir_paths.len(), tgt_count)?;
        raw.dir_tree_targets.validate("dir_tree_targets", raw.dir_paths.len(), tgt_count)?;
        raw.ext_repo_targets
            .validate("ext_repo_targets", raw.ext_repo_names.len(), tgt_count)?;

        let mut idx = Self {
            feature_flags: raw.feature_flags,
            created_at_secs: raw.created_at_secs,
            baseline_sha: raw.baseline_sha,
            flags_hash: raw.flags_hash,
            packages: raw.packages,
            targets: raw.targets,
            suite_members: raw.suite_members,
            target_rdeps: raw.target_rdeps,
            pruned_rdeps: raw.pruned_rdeps,
            file_paths: raw.file_paths,
            file_targets: raw.file_targets,
            pruned_file_paths: raw.pruned_file_paths,
            pruned_file_targets: raw.pruned_file_targets,
            file_dep_paths: raw.file_dep_paths,
            file_dep_pkgs: raw.file_dep_pkgs,
            file_dep_targets: raw.file_dep_targets,
            dir_paths: raw.dir_paths,
            dir_listing_pkgs: raw.dir_listing_pkgs,
            dir_listing_targets: raw.dir_listing_targets,
            dir_include_targets: raw.dir_include_targets,
            dir_tree_targets: raw.dir_tree_targets,
            ext_repo_names: raw.ext_repo_names,
            ext_repo_targets: raw.ext_repo_targets,
            pkg_targets: Csr::default(),
            member_to_suites: Csr::default(),
            label_to_target: FxHashMap::default(),
        };
        idx.rebuild_derived();
        Ok(idx)
    }

    #[inline]
    pub fn feature_flags(&self) -> u32 {
        self.feature_flags
    }

    #[inline]
    pub fn created_at_secs(&self) -> u64 {
        self.created_at_secs
    }

    #[inline]
    pub fn baseline_sha(&self) -> &str {
        &self.baseline_sha
    }

    #[inline]
    pub fn flags_hash(&self) -> &str {
        &self.flags_hash
    }

    #[inline]
    pub fn packages(&self) -> &[String] {
        &self.packages
    }

    #[inline]
    pub fn targets(&self) -> &[Tgr1Target] {
        &self.targets
    }

    #[inline]
    pub fn suite_members(&self) -> &Csr {
        &self.suite_members
    }

    #[inline]
    pub fn target_rdeps(&self) -> &Csr {
        &self.target_rdeps
    }

    #[inline]
    pub fn pruned_rdeps(&self) -> &Csr {
        &self.pruned_rdeps
    }

    #[inline]
    pub fn file_paths(&self) -> &[String] {
        &self.file_paths
    }

    #[inline]
    pub fn file_targets(&self) -> &Csr {
        &self.file_targets
    }

    #[inline]
    pub fn pruned_file_paths(&self) -> &[String] {
        &self.pruned_file_paths
    }

    #[inline]
    pub fn file_dep_paths(&self) -> &[String] {
        &self.file_dep_paths
    }

    #[inline]
    pub fn dir_paths(&self) -> &[String] {
        &self.dir_paths
    }

    #[inline]
    pub fn ext_repo_names(&self) -> &[String] {
        &self.ext_repo_names
    }

    #[inline]
    pub fn target_id(&self, label: &str) -> Option<u32> {
        self.label_to_target.get(label).copied()
    }

    /// Recomputes derived lookup structures (`pkg_targets`, `member_to_suites`, `label_to_target`).
    fn rebuild_derived(&mut self) {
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

    /// Transitively expands reached target IDs to any containing `mq-barrier` `test_suite`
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
        // Check exact path PLUS component-wise ancestors for TreeArtifacts!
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

        // I2: Stale-drift widening without Action IDs.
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
                    || Self::find_sorted(&self.file_dep_paths, p).is_some()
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

        // Layer 4: Strict external repo invalidation.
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
            // Always consult `file_dep_paths` regardless of filename extension so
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
                // Without FEAT_INCLUDE_ROOTS, conservatively seed discovering targets.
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

    /// Seeds enriched package BUILD `file_dep_targets` so cross-package consumers of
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

    /// Exports a mutable unvalidated copy of the underlying tables (for offline serialization/tests).
    pub fn to_raw(&self) -> Tgr1IndexRaw {
        Tgr1IndexRaw {
            feature_flags: self.feature_flags,
            created_at_secs: self.created_at_secs,
            baseline_sha: self.baseline_sha.clone(),
            flags_hash: self.flags_hash.clone(),
            packages: self.packages.clone(),
            targets: self.targets.clone(),
            suite_members: self.suite_members.clone(),
            target_rdeps: self.target_rdeps.clone(),
            pruned_rdeps: self.pruned_rdeps.clone(),
            file_paths: self.file_paths.clone(),
            file_targets: self.file_targets.clone(),
            pruned_file_paths: self.pruned_file_paths.clone(),
            pruned_file_targets: self.pruned_file_targets.clone(),
            file_dep_paths: self.file_dep_paths.clone(),
            file_dep_pkgs: self.file_dep_pkgs.clone(),
            file_dep_targets: self.file_dep_targets.clone(),
            dir_paths: self.dir_paths.clone(),
            dir_listing_pkgs: self.dir_listing_pkgs.clone(),
            dir_listing_targets: self.dir_listing_targets.clone(),
            dir_include_targets: self.dir_include_targets.clone(),
            dir_tree_targets: self.dir_tree_targets.clone(),
            ext_repo_names: self.ext_repo_names.clone(),
            ext_repo_targets: self.ext_repo_targets.clone(),
        }
    }

    /// Serializes `TGR1` to uncompressed little-endian bytes with CRC32 over `header[0..12] || payload`.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.to_raw().to_bytes()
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
        let version = crate::wire::read_u32_le(&data, 4)?;
        if version != TGR1_VERSION {
            bail!("TGR1 unsupported version {version} (expected {TGR1_VERSION})");
        }
        let feature_flags = crate::wire::read_u32_le(&data, 8)?;
        if (feature_flags & !TGR1_KNOWN_FEATURES) != 0 {
            bail!("TGR1 unknown feature flags: 0x{feature_flags:08x}");
        }
        let stored_crc = crate::wire::read_u32_le(&data, 12)?;
        let payload = &data[16..];
        let actual_crc = crc32_ieee_two_part(&data[0..12], payload);
        if stored_crc != actual_crc {
            bail!("TGR1 CRC32 mismatch: stored=0x{stored_crc:08x}, actual=0x{actual_crc:08x}");
        }

        let mut cur = Cursor::new(payload, "TGR1");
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
        validate_utf8_strictly_sorted("TGR1", "packages", &packages)?;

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

        let file_paths = read_sorted_keys(&mut cur, "TGR1", "files", &strings)?;
        let file_targets = read_csr(&mut cur, "file_targets", file_paths.len(), tgt_count)?;

        let pruned_file_paths = read_sorted_keys(&mut cur, "TGR1", "pruned_files", &strings)?;
        let pruned_file_targets = read_csr(
            &mut cur,
            "pruned_file_targets",
            pruned_file_paths.len(),
            tgt_count,
        )?;

        let file_dep_paths = read_sorted_keys(&mut cur, "TGR1", "file_deps", &strings)?;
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

        let dir_paths = read_sorted_keys(&mut cur, "TGR1", "dir_deps", &strings)?;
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

        let ext_repo_names = read_sorted_keys(&mut cur, "TGR1", "ext_repos", &strings)?;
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

        Self::admit(Tgr1IndexRaw {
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
        })
    }

    /// Pure allowlist reuse gate for `index-skr1` (enabled by default; opt out via `--force-rebuild`).
    ///
    /// Returns `ExactHit` when `baseline_sha == current_oid`, or `AllowlistSkip` when every
    /// drift change in `baseline_sha..current_oid` is a `Modified` leaf source file already
    /// present in `self.file_paths` (and outside root globals, `BUILD`, `.bzl`,
    /// `MODULE.bazel.lock`, `file_dep_paths`, and `extra_full_globs` including lockfile
    /// `recordedInputs`), with `lockfile_proven == true` and `TGR1_FEAT_DECLARED_EXTRA` set.
    /// Any unknown file, non-`Modified` status, or missing lockfile proof returns `Rebuild`.
    pub fn check_allowlist_reuse(&self, req: &Tgr1ReuseRequest<'_>) -> Tgr1ReuseDecision {
        let rebuild = Tgr1ReuseDecision::Rebuild;

        if self.baseline_sha.is_empty()
            || req.current_oid.is_empty()
            || self.baseline_sha == "HEAD"
            || req.current_oid == "HEAD"
        {
            return rebuild("unauthenticated baseline_sha or current_oid".into());
        }
        if self.flags_hash != req.expected_flags_hash {
            return rebuild(format!(
                "flags hash mismatch: index={} vs requested={}",
                self.flags_hash, req.expected_flags_hash
            ));
        }
        if (self.feature_flags & TGR1_FEAT_DECLARED_EXTRA) == 0 {
            return rebuild("existing TGR1 lacks TGR1_FEAT_DECLARED_EXTRA".into());
        }
        if req.require_workspace_complete
            && (self.feature_flags & TGR1_FEAT_WORKSPACE_COMPLETE) == 0
        {
            return rebuild("existing TGR1 lacks TGR1_FEAT_WORKSPACE_COMPLETE".into());
        }
        if req.require_query_meta
            && ((self.feature_flags & TGR1_FEAT_TARGET_META) == 0
                || (self.feature_flags & TGR1_FEAT_FILE_DEPS) == 0)
        {
            return rebuild("existing TGR1 lacks query metadata or FileDeps".into());
        }
        if self.baseline_sha == req.current_oid {
            return Tgr1ReuseDecision::ExactHit;
        }
        if !req.lockfile_proven {
            return rebuild(
                "MODULE.bazel exists without a valid MODULE.bazel.lock (lockfile_proven=false)"
                    .into(),
            );
        }
        let drift_changes = match req.drift {
            DriftInput::Available(c) => c,
            DriftInput::Unavailable => return rebuild("drift diff unavailable".into()),
        };
        for ch in drift_changes {
            let p = ch.path.as_str();
            if ch.kind != ChangeKind::Modified {
                return rebuild(format!(
                    "non-modify drift ({:?}) in {}..{}: {p}",
                    ch.kind, self.baseline_sha, req.current_oid
                ));
            }
            if is_root_global(p, req.extra_full_globs) {
                return rebuild(format!(
                    "global seed drift in {}..{}: {p}",
                    self.baseline_sha, req.current_oid
                ));
            }
            if is_build_file(p) || is_bzl_file(p) || p == "MODULE.bazel.lock" {
                return rebuild(format!(
                    "structural drift in {}..{}: {p}",
                    self.baseline_sha, req.current_oid
                ));
            }
            if Self::find_sorted(&self.file_dep_paths, p).is_some() {
                return rebuild(format!(
                    "file_dep drift in {}..{}: {p}",
                    self.baseline_sha, req.current_oid
                ));
            }
            if Self::find_sorted(&self.file_paths, p).is_none() {
                return rebuild(format!(
                    "path not in TGR1 leaf allowlist (file_paths) in {}..{}: {p}",
                    self.baseline_sha, req.current_oid
                ));
            }
        }
        Tgr1ReuseDecision::AllowlistSkip {
            modified_files: drift_changes.len(),
        }
    }
}

fn pkg_wildcard(pkg: &str) -> String {
    if pkg.is_empty() {
        "//:all".to_string()
    } else {
        format!("//{pkg}:all")
    }
}

impl Tgr1IndexRaw {
    /// Serializes raw `TGR1` tables into wire bytes with CRC32 over `header[0..12] || payload`.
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
}
