//! Legacy `SKR1` v2 data structures, binary codec, and `TGR1` diff adapter.
//!
//! Offline graph construction lives in `src/index_build.rs`, baseline storage in
//! `src/baseline.rs`, Git diffing in `src/git.rs`, and `mq-impact` in `src/mq_impact.rs`.

use std::collections::{BTreeSet, VecDeque};
use std::io::{Read, Write};
use std::path::Path;

use anyhow::{Context, Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::git::FileChange;
use crate::tcb::{self, DriftInput, LockChange, Skr1RawOutcome, TargetFilter, target_matches_filter};
use crate::tgr1::{
    TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE, TGR1_TARGET_IS_MANUAL,
    TGR1_TARGET_IS_MQ_BARRIER, Tgr1EvalRequest, Tgr1Index,
};
pub use crate::wire::{Csr, crc32_ieee};
use crate::wire::{
    Cursor, crc32_ieee_two_part, write_csr, write_lp_str, write_u32, write_u32_slice, write_u64,
};

pub const SKR1_MAGIC: &[u8; 4] = b"SKR1";
/// v2 covers header `feature_flags` inside the IEEE CRC32 checksum and rejects unknown feature bits.
pub const SKR1_VERSION: u32 = 2;
const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];
/// Hard cap on decompressed SKR1 payload bytes (512 MiB) to prevent zstd decompression bombs.
const MAX_SKR1_DECOMPRESSED_BYTES: u64 = 512 * 1024 * 1024;

pub const FEAT_FILE_DEPS: u32 = 1 << 0;
pub const FEAT_LISTING_DEPS: u32 = 1 << 1;
pub const FEAT_DECLARED_OVERLAY: u32 = 1 << 2;
pub const FEAT_INCLUDE_ROOTS: u32 = 1 << 3;
pub const FEAT_TARGET_META: u32 = 1 << 4;
/// Set when the index was built from the complete workspace universe (`//...`).
pub const FEAT_WORKSPACE_COMPLETE: u32 = 1 << 5;
const ALL_KNOWN_FEAT_BITS: u32 = FEAT_FILE_DEPS
    | FEAT_LISTING_DEPS
    | FEAT_DECLARED_OVERLAY
    | FEAT_INCLUDE_ROOTS
    | FEAT_TARGET_META
    | FEAT_WORKSPACE_COMPLETE;

pub const TARGET_IS_TEST: u32 = 1 << 0;
pub const TARGET_IS_MANUAL: u32 = 1 << 1;
pub const TARGET_IS_MQ_BARRIER: u32 = 1 << 2;
pub const TARGET_IS_MQ_ALWAYS_VERIFY: u32 = 1 << 3;
pub const TARGET_IS_MQ_IGNORE_AFFECTED: u32 = 1 << 4;
pub const TARGET_IS_TEST_SUITE: u32 = 1 << 5;
const ALL_KNOWN_TARGET_FLAGS: u32 = TARGET_IS_TEST
    | TARGET_IS_MANUAL
    | TARGET_IS_MQ_BARRIER
    | TARGET_IS_MQ_ALWAYS_VERIFY
    | TARGET_IS_MQ_IGNORE_AFFECTED
    | TARGET_IS_TEST_SUITE;

pub const ART_IS_TREE: u8 = 1 << 0;
const ALL_KNOWN_ART_FLAGS: u8 = ART_IS_TREE;
pub const ACT_DISCOVERS_INPUTS: u8 = 1 << 0;
pub const ACT_NO_CACHE: u8 = 1 << 1;
const ALL_KNOWN_ACT_FLAGS: u8 = ACT_DISCOVERS_INPUTS | ACT_NO_CACHE;

/// Compact flat CSR adjacency list (`offsets.len() == n + 1`).
#[derive(Debug, Clone, PartialEq, Eq)]

pub struct Skr1Target {
    pub label: String,
    pub pkg_id: u32,
    pub rule_class: String,
    pub flags: u32,
    pub tags: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Skr1Artifact {
    pub path: String,
    pub is_tree: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Skr1Action {
    pub target_id: u32,
    pub mnemonic: String,
    pub discovers_inputs: bool,
    pub is_no_cache: bool,
}

/// Complete, self-contained `SKR1` reverse index.
#[derive(Debug, Clone, Default)]
pub struct Skr1Index {
    pub feature_flags: u32,
    pub created_at_secs: u64,
    pub baseline_sha: String,
    pub flags_hash: String,

    pub packages: Vec<String>,
    pub pkg_to_id: FxHashMap<String, u32>,

    pub targets: Vec<Skr1Target>,
    pub label_to_target: FxHashMap<String, u32>,

    pub artifacts: Vec<Skr1Artifact>,
    pub path_to_artifacts: FxHashMap<String, Vec<u32>>,
    pub tree_prefixes: Vec<(String, u32)>,

    pub dep_set_count: u32,
    pub art_to_depsets: Csr,
    pub depset_to_parents: Csr,
    pub depset_to_actions: Csr,
    pub declared_depset_to_actions: Csr,

    pub actions: Vec<Skr1Action>,
    pub action_outputs: Csr,

    // Layer 2: Analysis FileDeps (`BUILD` / `.bzl` -> packages & targets)
    pub file_dep_paths: Vec<String>,
    pub file_dep_lookup: FxHashMap<String, usize>,
    pub file_dep_pkgs: Csr,
    pub file_dep_targets: Csr,

    // Layer 3: Analysis ListingDeps (`glob()` dirs -> packages & targets)
    pub listing_dir_paths: Vec<String>,
    pub listing_dir_lookup: FxHashMap<String, usize>,
    pub listing_dir_pkgs: Csr,
    pub listing_dir_targets: Csr,

    // Layer 4: External repos (`MODULE.bazel.lock` -> targets)
    pub ext_repo_names: Vec<String>,
    pub ext_repo_lookup: FxHashMap<String, usize>,
    pub ext_repo_targets: Csr,

    // C++ `-I` include roots -> discovering targets
    pub include_root_dirs: Vec<String>,
    pub include_root_targets: Csr,
    /// Action IDs explicitly covered by `declared_depset_to_actions` (populated by `rebuild_lookups`).
    pub declared_covered_actions: FxHashSet<u32>,
}

/// Output of `Skr1Index::evaluate_diff`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Skr1EvalOutcome {
    /// Resolved in memory with zero Bazel invocations.
    Resolved {
        /// Concrete target labels (`//pkg:target`).
        targets: BTreeSet<String>,
        /// Package wildcards (`//pkg:all`) emitted for `BUILD` / `.bzl` / `glob()` / new packages.
        wildcards: BTreeSet<String>,
        /// True if a global root seed (`MODULE.bazel`, `.bazelrc`, `.bazelversion`) triggered `//...`.
        full_rebuild: bool,
        /// Number of dirty actions widened via Stale-Drift Widening.
        widened_actions: usize,
        /// First impacted target carrying `mq-barrier`, checked BEFORE `manual` exclusion so
        /// manual policy-bearing `filegroup` barriers are never silently stripped.
        barrier_hit: Option<String>,
    },
    /// Must fall back to Bazel `query` / `cquery`.
    Fallback(String),
}

impl Skr1EvalOutcome {
    /// Combined Bazel target patterns ready for `--target_pattern_file`, preserving explicit suites.
    pub fn patterns_with_suites(&self, include_suites: &[String]) -> Option<Vec<String>> {
        match self {
            Skr1EvalOutcome::Fallback(_) => None,
            Skr1EvalOutcome::Resolved {
                targets,
                wildcards,
                full_rebuild,
                ..
            } => {
                if *full_rebuild {
                    return Some(tcb::full_rebuild_patterns(include_suites));
                }
                let mut out: BTreeSet<String> = BTreeSet::new();
                for w in wildcards {
                    out.insert(w.clone());
                }
                for t in targets {
                    out.insert(t.clone());
                }
                Some(out.into_iter().collect())
            }
        }
    }

    /// Combined Bazel target patterns ready for `--target_pattern_file`.
    pub fn patterns(&self) -> Option<Vec<String>> {
        self.patterns_with_suites(&[])
    }
}

/// Evaluation options for `Skr1Index::evaluate_diff`.
#[derive(Debug, Clone)]
pub struct Skr1EvalOptions {
    pub include_manual: bool,
    pub allow_stale_drift_widening: bool,
    pub require_flags_match: bool,
    pub extra_full_rebuild_paths: FxHashSet<String>,
    /// Explicit `test_suite` labels (e.g. `//rbe:verify_matrix`) whose transitive member targets
    /// bypass `manual` exclusion. If any requested suite is not indexed in SKR1, evaluation falls
    /// back cleanly to Bazel rather than silently omitting suite members.
    pub include_suites: Vec<String>,
}

impl Default for Skr1EvalOptions {
    fn default() -> Self {
        Self {
            include_manual: false,
            allow_stale_drift_widening: true,
            require_flags_match: true,
            extra_full_rebuild_paths: FxHashSet::default(),
            include_suites: Vec::new(),
        }
    }
}


impl Skr1Index {
    pub fn rebuild_lookups(&mut self) {
        self.pkg_to_id.clear();
        self.pkg_to_id.reserve(self.packages.len());
        for (i, p) in self.packages.iter().enumerate() {
            self.pkg_to_id.insert(p.clone(), i as u32);
        }
        self.label_to_target.clear();
        self.label_to_target.reserve(self.targets.len());
        for (i, t) in self.targets.iter().enumerate() {
            self.label_to_target.insert(t.label.clone(), i as u32);
        }
        self.path_to_artifacts.clear();
        self.tree_prefixes.clear();
        // Only workspace-relative source paths can ever match a Git diff path!
        // Skipping `bazel-out/` and `external/` eliminates ~95% of heap String/Vec allocations
        // during SKR1 load while preserving 100% of action-graph & TreeArtifact lookups.
        for (i, a) in self.artifacts.iter().enumerate() {
            if a.path.starts_with("bazel-out/")
                || a.path.starts_with("external/")
                || a.path.starts_with("../")
            {
                continue;
            }
            self.path_to_artifacts
                .entry(a.path.clone())
                .or_default()
                .push(i as u32);
            if a.is_tree && !a.path.is_empty() {
                self.tree_prefixes.push((a.path.clone(), i as u32));
            }
        }
        self.file_dep_lookup.clear();
        self.file_dep_lookup.reserve(self.file_dep_paths.len());
        for (i, p) in self.file_dep_paths.iter().enumerate() {
            self.file_dep_lookup.insert(p.clone(), i);
        }
        self.listing_dir_lookup.clear();
        self.listing_dir_lookup.reserve(self.listing_dir_paths.len());
        for (i, d) in self.listing_dir_paths.iter().enumerate() {
            self.listing_dir_lookup.insert(d.clone(), i);
        }
        self.ext_repo_lookup.clear();
        self.ext_repo_lookup.reserve(self.ext_repo_names.len());
        for (i, r) in self.ext_repo_names.iter().enumerate() {
            self.ext_repo_lookup.insert(r.clone(), i);
        }
        self.declared_covered_actions.clear();
        self.declared_covered_actions
            .extend(self.declared_depset_to_actions.edges.iter().copied());
    }

    /// Serializes this `Skr1Index` to bytes (uncompressed `SKR1`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut strings: Vec<&str> = Vec::new();
        let mut str_map: FxHashMap<&str, u32> = FxHashMap::default();
        fn intern_str<'a>(
            strings: &mut Vec<&'a str>,
            str_map: &mut FxHashMap<&'a str, u32>,
            s: &'a str,
        ) -> u32 {
            if let Some(&id) = str_map.get(s) {
                return id;
            }
            let id = strings.len() as u32;
            strings.push(s);
            str_map.insert(s, id);
            id
        }

        // Intern all strings in deterministic order.
        let pkg_sids: Vec<u32> = self
            .packages
            .iter()
            .map(|s| intern_str(&mut strings, &mut str_map, s))
            .collect();
        let tgt_rows: Vec<(u32, u32, u32, u32)> = self
            .targets
            .iter()
            .map(|t| {
                (
                    intern_str(&mut strings, &mut str_map, &t.label),
                    t.pkg_id,
                    intern_str(&mut strings, &mut str_map, &t.rule_class),
                    t.flags,
                )
            })
            .collect();
        let tgt_tags_adj: Vec<Vec<u32>> = self
            .targets
            .iter()
            .map(|t| {
                t.tags
                    .iter()
                    .map(|tag| intern_str(&mut strings, &mut str_map, tag))
                    .collect()
            })
            .collect();
        let tgt_tags_csr = Csr::from_adj(&tgt_tags_adj);

        let art_rows: Vec<(u32, u8)> = self
            .artifacts
            .iter()
            .map(|a| {
                (
                    intern_str(&mut strings, &mut str_map, &a.path),
                    if a.is_tree { ART_IS_TREE } else { 0 },
                )
            })
            .collect();
        let act_rows: Vec<(u32, u32, u8)> = self
            .actions
            .iter()
            .map(|a| {
                let mut f = 0u8;
                if a.discovers_inputs {
                    f |= ACT_DISCOVERS_INPUTS;
                }
                if a.is_no_cache {
                    f |= ACT_NO_CACHE;
                }
                (
                    a.target_id,
                    intern_str(&mut strings, &mut str_map, &a.mnemonic),
                    f,
                )
            })
            .collect();
        let fd_sids: Vec<u32> = self
            .file_dep_paths
            .iter()
            .map(|s| intern_str(&mut strings, &mut str_map, s))
            .collect();
        let ld_sids: Vec<u32> = self
            .listing_dir_paths
            .iter()
            .map(|s| intern_str(&mut strings, &mut str_map, s))
            .collect();
        let er_sids: Vec<u32> = self
            .ext_repo_names
            .iter()
            .map(|s| intern_str(&mut strings, &mut str_map, s))
            .collect();
        let ir_sids: Vec<u32> = self
            .include_root_dirs
            .iter()
            .map(|s| intern_str(&mut strings, &mut str_map, s))
            .collect();

        // Encode payload after the 16-byte fixed header prefix.
        let mut payload = Vec::with_capacity(64 * 1024);
        write_u64(&mut payload, self.created_at_secs);
        write_lp_str(&mut payload, &self.baseline_sha);
        write_lp_str(&mut payload, &self.flags_hash);

        // 1. String table
        write_u32(&mut payload, strings.len() as u32);
        for s in &strings {
            write_lp_str(&mut payload, s);
        }
        // 2. Packages
        write_u32_slice(&mut payload, &pkg_sids);
        // 3. Targets + tags CSR
        write_u32(&mut payload, tgt_rows.len() as u32);
        for (l, p, rc, f) in &tgt_rows {
            write_u32(&mut payload, *l);
            write_u32(&mut payload, *p);
            write_u32(&mut payload, *rc);
            write_u32(&mut payload, *f);
        }
        write_csr(&mut payload, &tgt_tags_csr);
        // 4. Artifacts
        write_u32(&mut payload, art_rows.len() as u32);
        for (p, f) in &art_rows {
            write_u32(&mut payload, *p);
            payload.push(*f);
        }
        // 5. DepSet DAG CSRs
        write_u32(&mut payload, self.dep_set_count);
        write_csr(&mut payload, &self.art_to_depsets);
        write_csr(&mut payload, &self.depset_to_parents);
        write_csr(&mut payload, &self.depset_to_actions);
        write_csr(&mut payload, &self.declared_depset_to_actions);
        // 6. Actions + outputs CSR
        write_u32(&mut payload, act_rows.len() as u32);
        for (t, m, f) in &act_rows {
            write_u32(&mut payload, *t);
            write_u32(&mut payload, *m);
            payload.push(*f);
        }
        write_csr(&mut payload, &self.action_outputs);
        // 7. FileDeps
        write_u32_slice(&mut payload, &fd_sids);
        write_csr(&mut payload, &self.file_dep_pkgs);
        write_csr(&mut payload, &self.file_dep_targets);
        // 8. ListingDeps
        write_u32_slice(&mut payload, &ld_sids);
        write_csr(&mut payload, &self.listing_dir_pkgs);
        write_csr(&mut payload, &self.listing_dir_targets);
        // 9. ExtRepos
        write_u32_slice(&mut payload, &er_sids);
        write_csr(&mut payload, &self.ext_repo_targets);
        // 10. IncludeRoots
        write_u32_slice(&mut payload, &ir_sids);
        write_csr(&mut payload, &self.include_root_targets);

        let mut out = Vec::with_capacity(16 + payload.len());
        out.extend_from_slice(SKR1_MAGIC);
        write_u32(&mut out, SKR1_VERSION);
        write_u32(&mut out, self.feature_flags);
        // R2-#3: CRC covers header[0..12] (magic, version, feature_flags) AND payload!
        let crc = crc32_ieee_two_part(&out[0..12], &payload);
        write_u32(&mut out, crc);
        out.extend_from_slice(&payload);
        out
    }

    /// Decodes `SKR1` bytes (transparently decompressing zstd if wrapped in `.skr1.zst`).
    pub fn from_bytes(raw: &[u8]) -> Result<Self> {
        let owned;
        let data = if raw.len() >= 4 && raw[..4] == ZSTD_MAGIC {
            let dec = zstd::Decoder::new(raw).context("failed to initialize zstd SKR1 decoder")?;
            let mut limited = dec.take(MAX_SKR1_DECOMPRESSED_BYTES + 1);
            let mut buf = Vec::new();
            limited
                .read_to_end(&mut buf)
                .context("failed to zstd-decompress SKR1")?;
            if (buf.len() as u64) > MAX_SKR1_DECOMPRESSED_BYTES {
                bail!(
                    "SKR1 zstd payload exceeds safety cap of {} bytes",
                    MAX_SKR1_DECOMPRESSED_BYTES
                );
            }
            owned = buf;
            owned.as_slice()
        } else {
            if (raw.len() as u64) > MAX_SKR1_DECOMPRESSED_BYTES {
                bail!(
                    "SKR1 raw payload exceeds safety cap of {} bytes",
                    MAX_SKR1_DECOMPRESSED_BYTES
                );
            }
            raw
        };

        if data.len() < 16 {
            bail!("SKR1 truncated header ({} bytes)", data.len());
        }
        if &data[0..4] != SKR1_MAGIC {
            bail!("invalid SKR1 magic: {:?}", &data[0..4]);
        }
        let version = u32::from_le_bytes(data[4..8].try_into().unwrap());
        if version != SKR1_VERSION {
            bail!("unsupported SKR1 version {version} (expected {SKR1_VERSION})");
        }
        let feature_flags = u32::from_le_bytes(data[8..12].try_into().unwrap());
        if (feature_flags & !ALL_KNOWN_FEAT_BITS) != 0 {
            bail!("SKR1 contains unknown feature_flags bits: {feature_flags:#010x}");
        }
        let expected_crc = u32::from_le_bytes(data[12..16].try_into().unwrap());
        let payload = &data[16..];
        let actual_crc = crc32_ieee_two_part(&data[0..12], payload);
        if actual_crc != expected_crc {
            bail!("SKR1 CRC32 mismatch: expected {expected_crc:#010x}, got {actual_crc:#010x}");
        }

        let mut cur = Cursor::new(payload, "SKR1");
        let created_at_secs = cur.read_u64()?;
        let baseline_sha = cur.read_lp_str()?;
        let flags_hash = cur.read_lp_str()?;

        // 1. String table (bounds-checked before preallocation)
        let str_count = cur.read_checked_count("string table", 4)?;
        let mut strings = Vec::with_capacity(str_count);
        for _ in 0..str_count {
            strings.push(cur.read_lp_str()?);
        }

        // 2. Packages
        let pkg_sids = cur.read_u32_vec("u32_vec")?;

        // 3. Targets + tags CSR
        let tgt_count = cur.read_checked_count("targets", 16)?;
        let mut raw_tgts = Vec::with_capacity(tgt_count);
        for _ in 0..tgt_count {
            raw_tgts.push((
                cur.read_u32()?,
                cur.read_u32()?,
                cur.read_u32()?,
                cur.read_u32()?,
            ));
        }
        let tgt_tags_csr = read_csr_unchecked(&mut cur)?;

        // 4. Artifacts
        let art_count = cur.read_checked_count("artifacts", 5)?;
        let mut raw_arts = Vec::with_capacity(art_count);
        for _ in 0..art_count {
            raw_arts.push((cur.read_u32()?, cur.read_u8()?));
        }

        // 5. DepSet DAG CSRs
        let dep_set_count = cur.read_u32()?;
        let art_to_depsets = read_csr_unchecked(&mut cur)?;
        let depset_to_parents = read_csr_unchecked(&mut cur)?;
        let depset_to_actions = read_csr_unchecked(&mut cur)?;
        let declared_depset_to_actions = read_csr_unchecked(&mut cur)?;

        // 6. Actions + outputs CSR
        let act_count = cur.read_checked_count("actions", 9)?;
        let mut raw_acts = Vec::with_capacity(act_count);
        for _ in 0..act_count {
            raw_acts.push((cur.read_u32()?, cur.read_u32()?, cur.read_u8()?));
        }
        let action_outputs = read_csr_unchecked(&mut cur)?;

        // 7. FileDeps
        let fd_sids = cur.read_u32_vec("u32_vec")?;
        let file_dep_pkgs = read_csr_unchecked(&mut cur)?;
        let file_dep_targets = read_csr_unchecked(&mut cur)?;

        // 8. ListingDeps
        let ld_sids = cur.read_u32_vec("u32_vec")?;
        let listing_dir_pkgs = read_csr_unchecked(&mut cur)?;
        let listing_dir_targets = read_csr_unchecked(&mut cur)?;

        // 9. ExtRepos
        let er_sids = cur.read_u32_vec("u32_vec")?;
        let ext_repo_targets = read_csr_unchecked(&mut cur)?;

        // 10. IncludeRoots
        let ir_sids = cur.read_u32_vec("u32_vec")?;
        let include_root_targets = read_csr_unchecked(&mut cur)?;

        if cur.remaining() != 0 {
            bail!(
                "SKR1 trailing unparsed payload ({} extra bytes)",
                cur.remaining()
            );
        }

        // Validate EVERY CSR and foreign-key ID before constructing index structures so a
        // corrupt or malicious file returns `Err` cleanly (never panics or silently corrupts).
        let n_str = strings.len();
        let n_pkg = pkg_sids.len();
        let n_ds = dep_set_count as usize;
        tgt_tags_csr.validate("tgt_tags", tgt_count, n_str)?;
        art_to_depsets.validate("art_to_depsets", art_count, n_ds)?;
        depset_to_parents.validate("depset_to_parents", n_ds, n_ds)?;
        depset_to_actions.validate("depset_to_actions", n_ds, act_count)?;
        declared_depset_to_actions.validate("declared_depset_to_actions", n_ds, act_count)?;
        action_outputs.validate("action_outputs", act_count, art_count)?;
        file_dep_pkgs.validate("file_dep_pkgs", fd_sids.len(), n_pkg)?;
        file_dep_targets.validate("file_dep_targets", fd_sids.len(), tgt_count)?;
        listing_dir_pkgs.validate("listing_dir_pkgs", ld_sids.len(), n_pkg)?;
        listing_dir_targets.validate("listing_dir_targets", ld_sids.len(), tgt_count)?;
        ext_repo_targets.validate("ext_repo_targets", er_sids.len(), tgt_count)?;
        include_root_targets.validate("include_root_targets", ir_sids.len(), tgt_count)?;

        // Count string-ID references so unique strings (~95% of artifact paths!) can be moved
        // directly out of `strings` with ZERO extra heap allocations.
        let mut str_refs = vec![0u32; n_str];
        let mut bump = |sid: u32| -> Result<()> {
            let slot = str_refs
                .get_mut(sid as usize)
                .ok_or_else(|| anyhow::anyhow!("SKR1 string id {sid} out of range"))?;
            *slot = slot.saturating_add(1);
            Ok(())
        };
        for &sid in &pkg_sids {
            bump(sid)?;
        }
        for &(ls, pid, rcs, flags) in &raw_tgts {
            if (pid as usize) >= n_pkg {
                bail!("SKR1 target pkg_id {pid} out of bounds (packages={n_pkg})");
            }
            if (flags & !ALL_KNOWN_TARGET_FLAGS) != 0 {
                bail!("SKR1 unknown target flag bits: {flags:#010x}");
            }
            bump(ls)?;
            bump(rcs)?;
        }
        for &ts in &tgt_tags_csr.edges {
            bump(ts)?;
        }
        for &(ps, fl) in &raw_arts {
            if (fl & !ALL_KNOWN_ART_FLAGS) != 0 {
                bail!("SKR1 unknown artifact flag bits: {fl:#04x}");
            }
            bump(ps)?;
        }
        for &(tid, ms, fl) in &raw_acts {
            if (tid as usize) >= tgt_count {
                bail!("SKR1 action target_id {tid} out of bounds (targets={tgt_count})");
            }
            if (fl & !ALL_KNOWN_ACT_FLAGS) != 0 {
                bail!("SKR1 unknown action flag bits: {fl:#04x}");
            }
            bump(ms)?;
        }
        for &s in &fd_sids {
            bump(s)?;
        }
        for &s in &ld_sids {
            bump(s)?;
        }
        for &s in &er_sids {
            bump(s)?;
        }
        for &s in &ir_sids {
            bump(s)?;
        }

        let mut take_str = |id: u32| -> String {
            let idx = id as usize;
            if str_refs[idx] <= 1 {
                str_refs[idx] = 0;
                std::mem::take(&mut strings[idx])
            } else {
                str_refs[idx] -= 1;
                strings[idx].clone()
            }
        };

        let mut packages = Vec::with_capacity(n_pkg);
        for sid in pkg_sids {
            packages.push(take_str(sid));
        }

        let mut targets = Vec::with_capacity(tgt_count);
        for (i, (ls, pid, rcs, flags)) in raw_tgts.into_iter().enumerate() {
            let tag_sids = tgt_tags_csr.neighbors(i);
            let mut tags = Vec::with_capacity(tag_sids.len());
            for &ts in tag_sids {
                tags.push(take_str(ts));
            }
            targets.push(Skr1Target {
                label: take_str(ls),
                pkg_id: pid,
                rule_class: take_str(rcs),
                flags,
                tags,
            });
        }

        let mut artifacts = Vec::with_capacity(art_count);
        for (ps, fl) in raw_arts {
            artifacts.push(Skr1Artifact {
                path: take_str(ps),
                is_tree: (fl & ART_IS_TREE) != 0,
            });
        }

        let mut actions = Vec::with_capacity(act_count);
        for (tid, ms, fl) in raw_acts {
            actions.push(Skr1Action {
                target_id: tid,
                mnemonic: take_str(ms),
                discovers_inputs: (fl & ACT_DISCOVERS_INPUTS) != 0,
                is_no_cache: (fl & ACT_NO_CACHE) != 0,
            });
        }

        let mut file_dep_paths = Vec::with_capacity(fd_sids.len());
        for s in fd_sids {
            file_dep_paths.push(take_str(s));
        }
        let mut listing_dir_paths = Vec::with_capacity(ld_sids.len());
        for s in ld_sids {
            listing_dir_paths.push(take_str(s));
        }
        let mut ext_repo_names = Vec::with_capacity(er_sids.len());
        for s in er_sids {
            ext_repo_names.push(take_str(s));
        }
        let mut include_root_dirs = Vec::with_capacity(ir_sids.len());
        for s in ir_sids {
            include_root_dirs.push(take_str(s));
        }

        // A23: Reject duplicate lookup keys in decoded SKR1 tables so no row is silently overwritten.
        let check_unique = |name: &str, items: &[String]| -> Result<()> {
            let mut seen = FxHashSet::with_capacity_and_hasher(items.len(), Default::default());
            for item in items {
                if !seen.insert(item.as_str()) {
                    bail!("SKR1 duplicate key in `{name}`: `{item}`");
                }
            }
            Ok(())
        };
        check_unique("packages", &packages)?;
        {
            let mut seen = FxHashSet::with_capacity_and_hasher(targets.len(), Default::default());
            for t in &targets {
                if !seen.insert(t.label.as_str()) {
                    bail!("SKR1 duplicate target label: `{}`", t.label);
                }
            }
        }
        check_unique("file_dep_paths", &file_dep_paths)?;
        check_unique("listing_dir_paths", &listing_dir_paths)?;
        check_unique("ext_repo_names", &ext_repo_names)?;
        check_unique("include_root_dirs", &include_root_dirs)?;

        if cur.remaining() != 0 {
            bail!(
                "SKR1 payload has {} trailing bytes after final section",
                cur.remaining()
            );
        }

        let mut idx = Self {
            feature_flags,
            created_at_secs,
            baseline_sha,
            flags_hash,
            packages,
            pkg_to_id: FxHashMap::default(),
            targets,
            label_to_target: FxHashMap::default(),
            artifacts,
            path_to_artifacts: FxHashMap::default(),
            tree_prefixes: Vec::new(),
            dep_set_count,
            art_to_depsets,
            depset_to_parents,
            depset_to_actions,
            declared_depset_to_actions,
            actions,
            action_outputs,
            file_dep_paths,
            file_dep_lookup: FxHashMap::default(),
            file_dep_pkgs,
            file_dep_targets,
            listing_dir_paths,
            listing_dir_lookup: FxHashMap::default(),
            listing_dir_pkgs,
            listing_dir_targets,
            ext_repo_names,
            ext_repo_lookup: FxHashMap::default(),
            ext_repo_targets,
            include_root_dirs,
            include_root_targets,
            declared_covered_actions: FxHashSet::default(),
        };
        idx.rebuild_lookups();
        Ok(idx)
    }

    /// Writes `SKR1` atomically to `path` (compresses with zstd iff `compress == true` or
    /// path ends with `.zst`).
    pub fn write_atomic(&self, path: &Path, compress: bool) -> Result<()> {
        let bytes = self.to_bytes();
        let use_zst = compress || path.extension().is_some_and(|e| e == "zst");
        crate::fs_atomic::write_atomic_with(path, 256 * 1024, |w| {
            if use_zst {
                let mut enc = zstd::Encoder::new(w, 3)?;
                enc.write_all(&bytes)?;
                enc.finish()?;
            } else {
                w.write_all(&bytes)?;
            }
            Ok(())
        })
        .with_context(|| format!("failed to write SKR1 to {}", path.display()))
    }

    /// Reverse BFS from artifact IDs through the inverted `DepSetOfFiles` + `Action` DAG.
    pub fn bfs_from_artifact_ids(
        &self,
        seed_art_ids: &[u32],
        widened_actions: &FxHashSet<u32>,
    ) -> (FxHashSet<u32>, BTreeSet<u32>) {
        let mut seen_art = FxHashSet::default();
        let mut seen_ds = FxHashSet::default();
        let mut seen_act = FxHashSet::default();
        let mut art_q = VecDeque::new();
        let mut ds_q = VecDeque::new();
        let mut hit_targets = BTreeSet::new();

        for &id in seed_art_ids {
            if seen_art.insert(id) {
                art_q.push_back(id);
            }
        }

        loop {
            while let Some(a) = art_q.pop_front() {
                for &ds in self.art_to_depsets.neighbors(a as usize) {
                    if seen_ds.insert(ds) {
                        ds_q.push_back(ds);
                    }
                }
            }
            if ds_q.is_empty() {
                break;
            }
            while let Some(ds) = ds_q.pop_front() {
                for &p in self.depset_to_parents.neighbors(ds as usize) {
                    if seen_ds.insert(p) {
                        ds_q.push_back(p);
                    }
                }
                for &act_id in self.depset_to_actions.neighbors(ds as usize) {
                    self.visit_action(act_id, &mut seen_act, &mut seen_art, &mut art_q, &mut hit_targets);
                }
                if !widened_actions.is_empty() {
                    for &act_id in self.declared_depset_to_actions.neighbors(ds as usize) {
                        if widened_actions.contains(&act_id) {
                            self.visit_action(
                                act_id,
                                &mut seen_act,
                                &mut seen_art,
                                &mut art_q,
                                &mut hit_targets,
                            );
                        }
                    }
                }
            }
        }

        (seen_act, hit_targets)
    }

    fn visit_action(
        &self,
        act_id: u32,
        seen_act: &mut FxHashSet<u32>,
        seen_art: &mut FxHashSet<u32>,
        art_q: &mut VecDeque<u32>,
        hit_targets: &mut BTreeSet<u32>,
    ) {
        if !seen_act.insert(act_id) {
            return;
        }
        hit_targets.insert(self.actions[act_id as usize].target_id);
        for &out in self.action_outputs.neighbors(act_id as usize) {
            if seen_art.insert(out) {
                art_q.push_back(out);
            }
        }
    }

    /// Evaluates a PR diff by converting this legacy `SKR1` index into `TGR1` and running
    /// the single `Tgr1Index` evaluation engine (`evaluate_diff_tgr1`).
    pub fn evaluate_diff(
        &self,
        base_sha: &str,
        pr_flags_hash: &str,
        drift_changes: &[FileChange],
        pr_changes: &[FileChange],
        changed_ext_repos: &[String],
        opts: &Skr1EvalOptions,
    ) -> Skr1EvalOutcome {
        evaluate_diff_tgr1(
            &Tgr1Index::from_skr1(self),
            base_sha,
            pr_flags_hash,
            drift_changes,
            pr_changes,
            changed_ext_repos,
            opts,
        )
    }
}


pub fn evaluate_diff_tgr1(
    idx: &Tgr1Index,
    base_sha: &str,
    pr_flags_hash: &str,
    drift_changes: &[FileChange],
    pr_changes: &[FileChange],
    changed_ext_repos: &[String],
    opts: &Skr1EvalOptions,
) -> Skr1EvalOutcome {
    // R2-#13 & R4-#16: `evaluate_diff` requires complete target metadata AND workspace coverage.
    if (idx.feature_flags & TGR1_FEAT_TARGET_META) == 0 {
        return Skr1EvalOutcome::Fallback(
            "TGR1 index lacks FEAT_TARGET_META; falling back to Bazel".into(),
        );
    }
    if (idx.feature_flags & TGR1_FEAT_WORKSPACE_COMPLETE) == 0 {
        return Skr1EvalOutcome::Fallback(
            "TGR1 index lacks FEAT_WORKSPACE_COMPLETE; falling back to Bazel".into(),
        );
    }
    let Ok(canon_drift) = crate::git::canonicalize_file_changes(drift_changes) else {
        return Skr1EvalOutcome::Fallback("non-canonical drift path or change kind".into());
    };
    let Ok(canon_pr) = crate::git::canonicalize_file_changes(pr_changes) else {
        return Skr1EvalOutcome::Fallback("non-canonical PR path or change kind".into());
    };
    let lockfile_touched = canon_pr
        .iter()
        .any(|c| c.path.as_str() == "MODULE.bazel.lock");
    let lock = if lockfile_touched && changed_ext_repos.is_empty() {
        LockChange::Global
    } else if lockfile_touched || !changed_ext_repos.is_empty() {
        LockChange::ChangedExact(changed_ext_repos.to_vec())
    } else {
        LockChange::Unchanged
    };
    let extra_globs: Vec<String> = opts.extra_full_rebuild_paths.iter().cloned().collect();
    let req = Tgr1EvalRequest {
        base_sha,
        pr_flags_hash,
        require_flags_match: opts.require_flags_match,
        allow_stale_drift_widening: opts.allow_stale_drift_widening,
        drift: DriftInput::Available(&canon_drift),
        pr_changes: &canon_pr,
        lock: &lock,
        extra_full_globs: &extra_globs,
        include_suites: &opts.include_suites,
        needs_exact_patterns: opts.include_manual,
        base_sha_mq_mode: false,
    };
    match idx.eval_raw(&req) {
        Skr1RawOutcome::Fallback(reason) => Skr1EvalOutcome::Fallback(reason),
        Skr1RawOutcome::Resolved {
            raw_target_ids,
            wildcards,
            full_rebuild,
            widened_actions,
        } => {
            // Check `mq-barrier` BEFORE filtering out `manual` targets!
            // (`Tgr1Index::eval_raw` already ran `expand_barrier_suites`.)
            let barrier_hit = raw_target_ids.iter().find_map(|&tid| {
                let t = &idx.targets[tid as usize];
                if t.label.starts_with("//") && (t.flags & TGR1_TARGET_IS_MQ_BARRIER) != 0 {
                    Some(t.label.clone())
                } else {
                    None
                }
            });
            if full_rebuild {
                return Skr1EvalOutcome::Resolved {
                    targets: BTreeSet::new(),
                    wildcards: BTreeSet::new(),
                    full_rebuild: true,
                    widened_actions,
                    barrier_hit,
                };
            }
            let suite_members = idx.expand_suites(&opts.include_suites);
            let ex_manual = if opts.include_manual {
                Vec::new()
            } else {
                vec!["manual".to_string()]
            };
            let allow_manual = |lbl: &str| {
                idx.label_to_target
                    .get(lbl)
                    .is_some_and(|tid| suite_members.contains(tid))
            };
            let filter = TargetFilter {
                rule_classes: &[],
                include_tags: &[],
                exclude_tags: &ex_manual,
                allow_manual_label: &allow_manual,
                drop_test_suites: false,
            };
            let mut target_labels = BTreeSet::new();
            for tid in raw_target_ids {
                let t = &idx.targets[tid as usize];
                if !t.label.starts_with("//") {
                    continue;
                }
                if !opts.include_manual
                    && (t.flags & TGR1_TARGET_IS_MANUAL) != 0
                    && !suite_members.contains(&tid)
                {
                    continue;
                }
                if target_matches_filter(&t.label, &t.rule_class, &t.tags, &filter) {
                    target_labels.insert(t.label.clone());
                }
            }
            Skr1EvalOutcome::Resolved {
                targets: target_labels,
                wildcards,
                full_rebuild: false,
                widened_actions,
                barrier_hit,
            }
        }
    }
}


fn read_csr_unchecked(cur: &mut Cursor<'_>) -> Result<Csr> {
    let offsets = cur.read_u32_vec("csr_offsets")?;
    let edges = cur.read_u32_vec("csr_edges")?;
    Ok(Csr { offsets, edges })
}
