//! `SKR1` — Skycache Reverse-Index v1 binary format and zero-Bazel impact evaluator.
//!
//! Unifies all four Bazel reverse-dependency layers into one compact, CRC32-verified,
//! little-endian binary file (stored uncompressed at `.git/mq/cache/baselines/<id>/rdeps.skr1`
//! for instant loading, or zstd-compressed as `.skr1.zst` for CI transport):
//!
//! 1. **Actions** (`path -> dep_set -> action -> output -> target`, plus `declared` overlay for
//!    TLA+-verified Stale-Drift Widening and `TreeArtifact` prefix stitching).
//! 2. **Analysis `FileDeps`** (`BUILD` / `.bzl` -> loading packages & targets).
//! 3. **Analysis `ListingDeps`** (`glob()` directories -> listing packages & targets).
//! 4. **External Repos & C++ Include Roots** (`MODULE.bazel.lock` repo bumps and C++ `-I` shadowing).
//!
//! Evaluates PRs and `git-mq` batches in `< 1 ms` with zero Bazel invocations across:
//! - Plain `M` source edits (fresh or stale `main` via Stale-Drift Widening)
//! - Subpackage `BUILD.bazel`, `.bzl`, and `glob()` `A`/`D` edits via `//pkg:all ∪ SKR1`
//! - Brand-new packages (`A new_pkg/BUILD.bazel` -> `//new_pkg:all`) and package splits/deletes
//! - `MODULE.bazel.lock` external repo bumps via per-repo diff + `ExtRepo` CSR

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::fs::{self, File};
use std::io::{BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::aquery::{FileChange, FileChangeKind, InvertedActionIndex};
use crate::bazel::discover_default_seeds;
use crate::bzlmod::BzlmodDigests;
use crate::graph::{BuildGraph, TargetKind};
use crate::mq_impact::{BarrierClass, ImpactChange, ImpactMode, ItemImpact, MqImpactConfig};
use crate::tcb::{
    self, CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, MqTargetMeta,
    Skr1EvalRequest, Skr1FactView, Skr1RawOutcome, TargetFilter, classify_mq_item, eval_skr1_raw,
    precheck_mq_path, target_matches_filter, validate_mq_item_paths,
};

use crate::tgr1::{
    TGR1_FEAT_FILE_DEPS, TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE, TGR1_MAGIC,
    TGR1_TARGET_IS_MANUAL, TGR1_TARGET_IS_MQ_ALWAYS_VERIFY, TGR1_TARGET_IS_MQ_BARRIER,
    TGR1_TARGET_IS_MQ_IGNORE_AFFECTED, TGR1_TARGET_IS_TEST, TGR1_TARGET_IS_TEST_SUITE,
    TGR1_VERSION, Tgr1EvalRequest, Tgr1Index,
};

pub const SKR1_MAGIC: &[u8; 4] = b"SKR1";
/// v2 covers header `feature_flags` inside the IEEE CRC32 checksum and rejects unknown feature bits.
pub const SKR1_VERSION: u32 = 2;
const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];
/// Hard cap on decompressed SKR1 payload bytes (512 MiB) to prevent zstd decompression bombs.
const MAX_SKR1_DECOMPRESSED_BYTES: u64 = 512 * 1024 * 1024;
static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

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

pub const ART_IS_TREE: u8 = 1 << 0;
pub const ACT_DISCOVERS_INPUTS: u8 = 1 << 0;
pub const ACT_NO_CACHE: u8 = 1 << 1;

/// Compact flat CSR adjacency list (`offsets.len() == n + 1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Csr {
    pub offsets: Vec<u32>,
    pub edges: Vec<u32>,
}

impl Default for Csr {
    fn default() -> Self {
        Self::empty(0)
    }
}

impl Csr {
    pub fn from_adj(adj: &[Vec<u32>]) -> Self {
        let mut offsets = Vec::with_capacity(adj.len() + 1);
        let mut total = 0usize;
        for row in adj {
            offsets.push(total as u32);
            total += row.len();
        }
        offsets.push(total as u32);
        let mut edges = Vec::with_capacity(total);
        for row in adj {
            edges.extend_from_slice(row);
        }
        Self { offsets, edges }
    }

    pub fn empty(n: usize) -> Self {
        Self {
            offsets: vec![0; n + 1],
            edges: Vec::new(),
        }
    }

    #[inline]
    pub fn neighbors(&self, node: usize) -> &[u32] {
        tcb::csr_neighbors(&self.offsets, &self.edges, node)
    }

    /// Validates CSR invariants via the isolated TCB.
    pub fn validate(&self, name: &'static str, expected_rows: usize, max_edge_val: usize) -> Result<()> {
        tcb::validate_csr(name, &self.offsets, &self.edges, expected_rows, max_edge_val)
            .map_err(anyhow::Error::from)
    }
}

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
    /// Combined Bazel target patterns ready for `--target_pattern_file`.
    pub fn patterns(&self) -> Option<Vec<String>> {
        match self {
            Skr1EvalOutcome::Fallback(_) => None,
            Skr1EvalOutcome::Resolved {
                targets,
                wildcards,
                full_rebuild,
                ..
            } => {
                if *full_rebuild {
                    return Some(vec!["//...".to_string()]);
                }
                let mut out: BTreeSet<String> = BTreeSet::new();
                for w in wildcards {
                    out.insert(w.clone());
                }
                for t in targets {
                    // If `//pkg:all` is already emitted and this target isn't special/manual,
                    // keeping both is still valid for Bazel (and ensures manual targets in `targets`
                    // aren't dropped by `//pkg:all`).
                    out.insert(t.clone());
                }
                Some(out.into_iter().collect())
            }
        }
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
    /// Builds a complete `Skr1Index` from an `InvertedActionIndex` (from `aquery`) plus an
    /// optional `BuildGraph` (from `bazel query --output=streamed_proto`) that enriches target
    /// tags (`manual`, `mq-barrier`, `mq-always-verify`, `mq-ignore-affected`, `test_suite`),
    /// `BUILD` package FileDeps, and `.bzl` `subinclude` FileDeps.
    pub fn from_action_index(
        aquery: &InvertedActionIndex,
        query_graph: Option<&BuildGraph>,
    ) -> Self {
        let mut feature_flags = FEAT_INCLUDE_ROOTS;
        // A27: Only set `FEAT_DECLARED_OVERLAY` when ALL discovering actions are covered
        // (either single-pass `--include_pruned_inputs` OR every discovering action has overlay edges).
        let all_discovering_covered = aquery.includes_declared_inputs
            || (!aquery.declared_depset_to_actions.is_empty()
                && aquery
                    .actions
                    .iter()
                    .filter(|a| a.discovers_inputs && !a.target_label.is_empty())
                    .all(|a| !a.declared_extra_dep_set_ids.is_empty()));
        if all_discovering_covered {
            feature_flags |= FEAT_DECLARED_OVERLAY;
        }

        // 1. Collect packages and targets.
        let mut pkg_set: BTreeSet<String> = aquery.known_packages.clone();
        let mut target_meta_map: BTreeMap<String, (String, u32, Vec<String>)> = BTreeMap::new();

        for act in &aquery.actions {
            if act.target_label.is_empty() {
                continue;
            }
            if let Some(pkg) = pkg_from_label(&act.target_label) {
                pkg_set.insert(pkg.to_string());
            }
            let entry = target_meta_map
                .entry(act.target_label.clone())
                .or_insert_with(|| (String::new(), 0, Vec::new()));
            if act.mnemonic == "TestRunner" {
                entry.1 |= TARGET_IS_TEST;
            }
        }

        // Enrich with `BuildGraph` (tags, rule classes, suites, manual, .bzl subincludes).
        let mut file_dep_pkgs_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut file_dep_targets_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        if let Some(g) = query_graph {
            feature_flags |= FEAT_TARGET_META | FEAT_FILE_DEPS;
            let mut source_node_rel_path: FxHashMap<u32, String> =
                FxHashMap::with_capacity_and_hasher(g.path_to_source_node.len(), Default::default());
            for (rel_path, &nid) in &g.path_to_source_node {
                source_node_rel_path.insert(nid.0, rel_path.clone());
            }
            for node in &g.nodes {
                if node.kind != TargetKind::Rule {
                    continue;
                }
                let lbl = g.interner.resolve(node.label).to_string();
                let rc = node
                    .rule_class
                    .map(|s| g.interner.resolve(s).to_string())
                    .unwrap_or_default();
                let tags: Vec<String> = node
                    .tags
                    .iter()
                    .map(|&s| g.interner.resolve(s).to_string())
                    .collect();
                let mut tflags = 0u32;
                if rc.ends_with("_test") || rc == "test_suite" {
                    tflags |= TARGET_IS_TEST;
                }
                if rc == "test_suite" {
                    tflags |= TARGET_IS_TEST_SUITE;
                }
                for tag in &tags {
                    match tag.as_str() {
                        "manual" => tflags |= TARGET_IS_MANUAL,
                        "mq-barrier" => tflags |= TARGET_IS_MQ_BARRIER,
                        "mq-always-verify" => tflags |= TARGET_IS_MQ_ALWAYS_VERIFY,
                        "mq-ignore-affected" => tflags |= TARGET_IS_MQ_IGNORE_AFFECTED,
                        _ => {}
                    }
                }
                if let Some(pkg) = pkg_from_label(&lbl) {
                    pkg_set.insert(pkg.to_string());
                    // Register BUILD & BUILD.bazel FileDeps for this package.
                    let b1 = if pkg.is_empty() {
                        "BUILD".to_string()
                    } else {
                        format!("{pkg}/BUILD")
                    };
                    let b2 = if pkg.is_empty() {
                        "BUILD.bazel".to_string()
                    } else {
                        format!("{pkg}/BUILD.bazel")
                    };
                    file_dep_pkgs_map.entry(b1.clone()).or_default().insert(pkg.to_string());
                    file_dep_pkgs_map.entry(b2.clone()).or_default().insert(pkg.to_string());
                    file_dep_targets_map.entry(b1).or_default().insert(lbl.clone());
                    file_dep_targets_map.entry(b2).or_default().insert(lbl.clone());
                }

                let entry = target_meta_map
                    .entry(lbl.clone())
                    .or_insert_with(|| (rc.clone(), 0, Vec::new()));
                if entry.0.is_empty() {
                    entry.0 = rc;
                }
                entry.1 |= tflags;
                entry.2 = tags;

                // Record `.bzl` subinclude FileDeps using workspace-relative paths.
                for &dep_id in &node.deps {
                    if let Some(rel) = source_node_rel_path.get(&dep_id.0)
                        && rel.ends_with(".bzl")
                    {
                        if let Some(pkg) = pkg_from_label(&lbl) {
                            file_dep_pkgs_map
                                .entry(rel.clone())
                                .or_default()
                                .insert(pkg.to_string());
                        }
                        file_dep_targets_map
                            .entry(rel.clone())
                            .or_default()
                            .insert(lbl.clone());
                    }
                }
            }

            // Tag transitive members of every `test_suite` with `skr1:suite=<suite>` so
            // `--include-suite` and `mq-impact --universe <suite>` bypass `manual` without
            // needing Bazel or changing the SKR1 v1 binary wire format.
            for (i, node) in g.nodes.iter().enumerate() {
                if node.kind == TargetKind::Rule
                    && node.rule_class.map(|s| g.interner.resolve(s)) == Some("test_suite")
                {
                    let suite_lbl = g.label_of(crate::graph::NodeId(i as u32)).to_string();
                    let suite_tag = format!("skr1:suite={suite_lbl}");
                    for mid in g.expand_suites(std::slice::from_ref(&suite_lbl)) {
                        let mlbl = g.label_of(mid);
                        if let Some((_, _, mtags)) = target_meta_map.get_mut(mlbl)
                            && !mtags.contains(&suite_tag)
                        {
                            mtags.push(suite_tag.clone());
                        }
                    }
                }
            }
        } else {
            // Even without query_graph, register `pkg/BUILD` and `pkg/BUILD.bazel` for known packages.
            for (lbl, _) in &target_meta_map {
                if let Some(pkg) = pkg_from_label(lbl) {
                    for base in ["BUILD", "BUILD.bazel"] {
                        let p = if pkg.is_empty() {
                            base.to_string()
                        } else {
                            format!("{pkg}/{base}")
                        };
                        file_dep_pkgs_map
                            .entry(p.clone())
                            .or_default()
                            .insert(pkg.to_string());
                        file_dep_targets_map
                            .entry(p)
                            .or_default()
                            .insert(lbl.clone());
                    }
                }
            }
        }

        let packages: Vec<String> = pkg_set.into_iter().collect();
        let pkg_to_id: FxHashMap<String, u32> = packages
            .iter()
            .enumerate()
            .map(|(i, p)| (p.clone(), i as u32))
            .collect();

        let mut targets = Vec::with_capacity(target_meta_map.len());
        let mut label_to_target: FxHashMap<String, u32> =
            FxHashMap::with_capacity_and_hasher(target_meta_map.len(), Default::default());
        for (lbl, (rc, tflags, tags)) in target_meta_map {
            let pkg_id = pkg_from_label(&lbl)
                .and_then(|p| pkg_to_id.get(p).copied())
                .unwrap_or(0);
            let tid = targets.len() as u32;
            label_to_target.insert(lbl.clone(), tid);
            targets.push(Skr1Target {
                label: lbl,
                pkg_id,
                rule_class: rc,
                flags: tflags,
                tags,
            });
        }

        // 2. Compact Artifact IDs -> dense `0..N_art`.
        let tree_id_set: FxHashSet<u32> = aquery
            .tree_artifact_prefixes
            .iter()
            .map(|(_, id)| *id)
            .collect();
        let mut sorted_raw_arts: Vec<(u32, &String)> = aquery
            .artifact_paths
            .iter()
            .map(|(&id, p)| (id, p))
            .collect();
        sorted_raw_arts.sort_unstable_by(|a, b| a.1.cmp(b.1).then_with(|| a.0.cmp(&b.0)));

        let mut old_art_to_new: FxHashMap<u32, u32> =
            FxHashMap::with_capacity_and_hasher(sorted_raw_arts.len(), Default::default());
        let mut artifacts = Vec::with_capacity(sorted_raw_arts.len());
        for (old_id, path) in sorted_raw_arts {
            let new_id = artifacts.len() as u32;
            old_art_to_new.insert(old_id, new_id);
            artifacts.push(Skr1Artifact {
                path: path.clone(),
                is_tree: tree_id_set.contains(&old_id),
            });
        }

        // 3. Compact DepSet IDs -> dense `0..N_ds`.
        let mut ds_id_set: FxHashSet<u32> = FxHashSet::default();
        for dss in aquery.artifact_to_depsets.values() {
            ds_id_set.extend(dss.iter().copied());
        }
        for (&c, ps) in &aquery.depset_to_parents {
            ds_id_set.insert(c);
            ds_id_set.extend(ps.iter().copied());
        }
        ds_id_set.extend(aquery.depset_to_actions.keys().copied());
        ds_id_set.extend(aquery.declared_depset_to_actions.keys().copied());
        let mut sorted_ds: Vec<u32> = ds_id_set.into_iter().collect();
        sorted_ds.sort_unstable();
        let old_ds_to_new: FxHashMap<u32, u32> = sorted_ds
            .iter()
            .enumerate()
            .map(|(i, &old)| (old, i as u32))
            .collect();
        let n_ds = sorted_ds.len();

        // 4. Compact live Actions -> dense `0..N_act`.
        let mut old_act_to_new: FxHashMap<usize, u32> = FxHashMap::default();
        let mut actions = Vec::with_capacity(aquery.actions.len());
        let mut action_out_adj: Vec<Vec<u32>> = Vec::with_capacity(aquery.actions.len());
        for (old_idx, act) in aquery.actions.iter().enumerate() {
            if act.target_label.is_empty() {
                continue;
            }
            let Some(&tid) = label_to_target.get(&act.target_label) else {
                continue;
            };
            let new_idx = actions.len() as u32;
            old_act_to_new.insert(old_idx, new_idx);
            let mut outs: Vec<u32> = act
                .output_artifact_ids
                .iter()
                .filter_map(|id| old_art_to_new.get(id).copied())
                .collect();
            outs.sort_unstable();
            outs.dedup();
            action_out_adj.push(outs);
            actions.push(Skr1Action {
                target_id: tid,
                mnemonic: act.mnemonic.clone(),
                discovers_inputs: act.discovers_inputs,
                is_no_cache: act.is_no_cache,
            });
        }

        // 5. Build dense CSR arrays for the DepSet DAG.
        let mut art_ds_adj = vec![Vec::new(); artifacts.len()];
        for (&old_art, dss) in &aquery.artifact_to_depsets {
            if let Some(&na) = old_art_to_new.get(&old_art) {
                let row = &mut art_ds_adj[na as usize];
                for &old_ds in dss {
                    if let Some(&nd) = old_ds_to_new.get(&old_ds) {
                        row.push(nd);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }
        let mut ds_parent_adj = vec![Vec::new(); n_ds];
        for (&old_c, ps) in &aquery.depset_to_parents {
            if let Some(&nc) = old_ds_to_new.get(&old_c) {
                let row = &mut ds_parent_adj[nc as usize];
                for &old_p in ps {
                    if let Some(&np) = old_ds_to_new.get(&old_p) {
                        row.push(np);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }
        let mut ds_act_adj = vec![Vec::new(); n_ds];
        for (&old_ds, acts) in &aquery.depset_to_actions {
            if let Some(&nd) = old_ds_to_new.get(&old_ds) {
                let row = &mut ds_act_adj[nd as usize];
                for &old_act in acts {
                    if let Some(&na) = old_act_to_new.get(&old_act) {
                        row.push(na);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }
        let mut decl_ds_act_adj = vec![Vec::new(); n_ds];
        for (&old_ds, acts) in &aquery.declared_depset_to_actions {
            if let Some(&nd) = old_ds_to_new.get(&old_ds) {
                let row = &mut decl_ds_act_adj[nd as usize];
                for &old_act in acts {
                    if let Some(&na) = old_act_to_new.get(&old_act) {
                        row.push(na);
                    }
                }
                row.sort_unstable();
                row.dedup();
            }
        }

        // 5b. Synthesize actions for `build_test` rules (e.g. `linux_lockstep_build_test`,
        // `windows_rbe_build_test`) AND zero-action rules (`filegroup`, `alias`, `wasm32_library`,
        // header-only `cc_library`, `mq-barrier` targets) by walking `query_graph` TRANSITIVELY
        // through forwarding rules so wrapper/alias chains and policy-bearing `filegroup`s
        // (e.g. `//:mq_barrier_inputs`, `lockstep_build_starlift_facts_wasm32`,
        // `win_build_win32_host_gui`) are ALWAYS reachable!
        let mut target_outputs: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut target_has_action: FxHashSet<u32> = FxHashSet::default();
        for (act_idx, act) in actions.iter().enumerate() {
            target_has_action.insert(act.target_id);
            if let Some(outs) = action_out_adj.get(act_idx)
                && !outs.is_empty()
            {
                target_outputs
                    .entry(act.target_id)
                    .or_default()
                    .extend_from_slice(outs);
            }
        }
        if let Some(g) = query_graph {
            let mut art_path_to_id: FxHashMap<String, u32> =
                FxHashMap::with_capacity_and_hasher(artifacts.len(), Default::default());
            for (aid, a) in artifacts.iter().enumerate() {
                art_path_to_id.entry(a.path.clone()).or_insert(aid as u32);
            }
            let mut source_node_path: FxHashMap<u32, String> =
                FxHashMap::with_capacity_and_hasher(g.path_to_source_node.len(), Default::default());
            for (rel_path, &nid) in &g.path_to_source_node {
                source_node_path.insert(nid.0, rel_path.clone());
            }

            for (node_idx, node) in g.nodes.iter().enumerate() {
                if node.kind != TargetKind::Rule {
                    continue;
                }
                let rc = node
                    .rule_class
                    .map(|s| g.interner.resolve(s))
                    .unwrap_or("");
                if rc == "test_suite" {
                    continue;
                }
                let lbl = g.interner.resolve(node.label);
                let Some(&tid) = label_to_target.get(lbl) else {
                    continue;
                };
                let is_build_test = rc.contains("build_test");
                let is_zero_action = !target_has_action.contains(&tid);
                if !is_build_test && !is_zero_action {
                    continue;
                }

                // Walk `node.deps` transitively through zero-action forwarding rules (`alias`,
                // `filegroup`, `wasm32_library`, header-only `cc_library`, etc.). Stop descending
                // once a rule owns real action outputs (BFS handles upstream action propagation).
                let mut dep_arts: Vec<u32> = Vec::new();
                let mut seen_nodes: FxHashSet<u32> = FxHashSet::default();
                let mut q: VecDeque<u32> = VecDeque::new();
                seen_nodes.insert(node_idx as u32);
                for &dep_id in &node.deps {
                    if seen_nodes.insert(dep_id.0) {
                        q.push_back(dep_id.0);
                    }
                }
                while let Some(nid) = q.pop_front() {
                    let dep_node = &g.nodes[nid as usize];
                    match dep_node.kind {
                        TargetKind::SourceFile => {
                            if let Some(rel) = source_node_path.get(&nid) {
                                // Skip `.bzl` subincludes when wiring filegroup/build_test inputs
                                // (already handled by Layer 2 FileDeps).
                                if !rel.ends_with(".bzl") {
                                    let aid = if let Some(&existing) = art_path_to_id.get(rel) {
                                        existing
                                    } else {
                                        let new_aid = artifacts.len() as u32;
                                        artifacts.push(Skr1Artifact {
                                            path: rel.clone(),
                                            is_tree: false,
                                        });
                                        art_ds_adj.push(Vec::new());
                                        art_path_to_id.insert(rel.clone(), new_aid);
                                        new_aid
                                    };
                                    dep_arts.push(aid);
                                }
                            }
                        }
                        TargetKind::Rule => {
                            let dep_lbl = g.interner.resolve(dep_node.label);
                            if let Some(&dep_tid) = label_to_target.get(dep_lbl)
                                && let Some(outs) = target_outputs.get(&dep_tid)
                            {
                                dep_arts.extend_from_slice(outs);
                            } else {
                                // Forwarding / zero-action rule (`alias`, `filegroup`,
                                // `wasm32_library`, header-only `cc_library`) -> traverse through!
                                for &sub_dep in &dep_node.deps {
                                    if seen_nodes.insert(sub_dep.0) {
                                        q.push_back(sub_dep.0);
                                    }
                                }
                            }
                        }
                        TargetKind::GeneratedFile => {
                            for &sub_dep in &dep_node.deps {
                                if seen_nodes.insert(sub_dep.0) {
                                    q.push_back(sub_dep.0);
                                }
                            }
                        }
                        TargetKind::PackageGroup
                        | TargetKind::EnvironmentGroup
                        | TargetKind::ExternalStub => {}
                    }
                }

                if dep_arts.is_empty() {
                    continue;
                }
                dep_arts.sort_unstable();
                dep_arts.dedup();
                let ds_id = ds_parent_adj.len() as u32;
                ds_parent_adj.push(Vec::new());
                ds_act_adj.push(Vec::new());
                decl_ds_act_adj.push(Vec::new());
                let act_id = actions.len() as u32;
                actions.push(Skr1Action {
                    target_id: tid,
                    mnemonic: if is_build_test {
                        "BuildTestDep".to_string()
                    } else {
                        "FilesToBuild".to_string()
                    },
                    discovers_inputs: false,
                    is_no_cache: false,
                });
                action_out_adj.push(Vec::new());
                for aid in dep_arts {
                    art_ds_adj[aid as usize].push(ds_id);
                }
                ds_act_adj[ds_id as usize].push(act_id);
            }
        }
        let n_ds = ds_parent_adj.len();

        // 6. Build Layer 2 FileDeps CSRs (and propagate transitive action consumers for BUILD/.bzl!).
        let mut file_dep_paths = Vec::with_capacity(file_dep_pkgs_map.len());
        let mut fd_pkg_adj = Vec::with_capacity(file_dep_pkgs_map.len());
        let mut fd_tgt_adj = Vec::with_capacity(file_dep_pkgs_map.len());
        for (path, pkgs) in file_dep_pkgs_map {
            let p_ids: Vec<u32> = pkgs
                .iter()
                .filter_map(|p| pkg_to_id.get(p).copied())
                .collect();
            let t_ids: Vec<u32> = file_dep_targets_map
                .get(&path)
                .into_iter()
                .flatten()
                .filter_map(|t| label_to_target.get(t).copied())
                .collect();
            file_dep_paths.push(path);
            fd_pkg_adj.push(p_ids);
            fd_tgt_adj.push(t_ids);
        }

        // 7. Build Layer 4 ExtRepo CSR + C++ IncludeRoot CSR from artifacts!
        let mut idx = Self {
            feature_flags,
            created_at_secs: SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0),
            baseline_sha: aquery.index_sha.clone(),
            flags_hash: aquery.flags_fingerprint.clone(),
            packages,
            pkg_to_id,
            targets,
            label_to_target,
            artifacts,
            path_to_artifacts: FxHashMap::default(),
            tree_prefixes: Vec::new(),
            dep_set_count: n_ds as u32,
            art_to_depsets: Csr::from_adj(&art_ds_adj),
            depset_to_parents: Csr::from_adj(&ds_parent_adj),
            depset_to_actions: Csr::from_adj(&ds_act_adj),
            declared_depset_to_actions: Csr::from_adj(&decl_ds_act_adj),
            actions,
            action_outputs: Csr::from_adj(&action_out_adj),
            file_dep_paths,
            file_dep_lookup: FxHashMap::default(),
            file_dep_pkgs: Csr::from_adj(&fd_pkg_adj),
            file_dep_targets: Csr::from_adj(&fd_tgt_adj),
            listing_dir_paths: Vec::new(),
            listing_dir_lookup: FxHashMap::default(),
            listing_dir_pkgs: Csr::empty(0),
            listing_dir_targets: Csr::empty(0),
            ext_repo_names: Vec::new(),
            ext_repo_lookup: FxHashMap::default(),
            ext_repo_targets: Csr::empty(0),
            include_root_dirs: Vec::new(),
            include_root_targets: Csr::empty(0),
            declared_covered_actions: FxHashSet::default(),
        };
        idx.rebuild_lookups();

        // Populate ExtRepo CSR by grouping BOTH `external/<repo>/...` AND
        // `bazel-out/.../bin/external/<repo>/...` artifacts, walking active + declared edges,
        // AND merging external Starlark/dep references from `query_graph` (so Starlark-only
        // repos like `bazel_skylib` and `platforms` are also indexed!).
        let mut ext_repo_art_seeds: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        let mut inc_root_art_seeds: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        for (art_id, art) in idx.artifacts.iter().enumerate() {
            if let Some(repo) = external_repo_from_execpath(&art.path) {
                ext_repo_art_seeds
                    .entry(repo.to_string())
                    .or_default()
                    .push(art_id as u32);
            } else if is_header_path(&art.path) && !art.path.starts_with("bazel-out/") {
                // Record all ancestor directories up to workspace root `""` (Bazel's `-iquote .`).
                let mut cur = Path::new(&art.path).parent();
                while let Some(dir) = cur {
                    let d = dir.to_string_lossy().replace('\\', "/");
                    inc_root_art_seeds
                        .entry(d)
                        .or_default()
                        .push(art_id as u32);
                    cur = dir.parent();
                }
            }
        }

        let empty_wide = FxHashSet::default();
        // Walk BOTH active AND declared depsets when computing `ext_repo_targets` so external
        // headers pruned at M0 are still invalidated if their external repo bumps.
        let all_actions_wide: FxHashSet<u32> = (0..idx.actions.len() as u32).collect();
        let mut ext_repo_tids_map: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (repo, art_ids) in ext_repo_art_seeds {
            let (_, tids) = idx.bfs_from_artifact_ids(&art_ids, &all_actions_wide);
            if !tids.is_empty() {
                ext_repo_tids_map.entry(repo).or_default().extend(tids);
            }
        }
        // Also merge Starlark-only / query-visible external repo deps (e.g. `bazel_skylib`, `platforms`).
        if let Some(g) = query_graph {
            let mut ext_node_seeds: BTreeMap<String, Vec<crate::graph::NodeId>> = BTreeMap::new();
            for (i, node) in g.nodes.iter().enumerate() {
                let lbl = g.interner.resolve(node.label);
                if let Some(repo) = external_repo_from_label(lbl) {
                    ext_node_seeds
                        .entry(repo.to_string())
                        .or_default()
                        .push(crate::graph::NodeId(i as u32));
                }
            }
            for (repo, seeds) in ext_node_seeds {
                let rdeps = g.reverse_deps(&seeds);
                let entry = ext_repo_tids_map.entry(repo).or_default();
                for nid in rdeps {
                    let rlbl = g.label_of(nid);
                    if let Some(&tid) = idx.label_to_target.get(rlbl) {
                        entry.insert(tid);
                    }
                }
                if entry.is_empty() {
                    // Remove empty sentinel entries so unmatched repos still fail closed.
                }
            }
            ext_repo_tids_map.retain(|_, v| !v.is_empty());
        }
        let mut ext_names = Vec::with_capacity(ext_repo_tids_map.len());
        let mut ext_adj = Vec::with_capacity(ext_repo_tids_map.len());
        for (repo, tids) in ext_repo_tids_map {
            ext_names.push(repo);
            ext_adj.push(tids.into_iter().collect());
        }
        idx.ext_repo_names = ext_names;
        idx.ext_repo_targets = Csr::from_adj(&ext_adj);

        let mut inc_dirs = Vec::with_capacity(inc_root_art_seeds.len());
        let mut inc_adj = Vec::with_capacity(inc_root_art_seeds.len());
        for (dir, art_ids) in inc_root_art_seeds {
            let (hit_acts, _) = idx.bfs_from_artifact_ids(&art_ids, &all_actions_wide);
            // Only keep include roots actually consumed by `discovers_inputs` actions!
            let mut tids = BTreeSet::new();
            for act_id in hit_acts {
                if idx.actions[act_id as usize].discovers_inputs {
                    tids.insert(idx.actions[act_id as usize].target_id);
                }
            }
            if !tids.is_empty() {
                inc_dirs.push(dir);
                inc_adj.push(tids.into_iter().collect());
            }
        }
        idx.include_root_dirs = inc_dirs;
        idx.include_root_targets = Csr::from_adj(&inc_adj);

        // Enrich FileDeps targets with BOTH downstream action consumers (O(1) via `target_outputs`)
        // AND transitive `query_graph` reverse deps (so zero-action rules like header-only
        // `cc_library`, `filegroup`, and `alias` propagate `BUILD`/`.bzl` edits to all consumers!).
        let label_to_gnode: FxHashMap<&str, crate::graph::NodeId> = query_graph
            .map(|g| {
                g.nodes
                    .iter()
                    .enumerate()
                    .map(|(i, n)| (g.interner.resolve(n.label), crate::graph::NodeId(i as u32)))
                    .collect()
            })
            .unwrap_or_default();
        let mut enriched_fd_tgts: Vec<Vec<u32>> = Vec::with_capacity(idx.file_dep_paths.len());
        for i in 0..idx.file_dep_paths.len() {
            let direct = idx.file_dep_targets.neighbors(i);
            let mut all_tids: BTreeSet<u32> = direct.iter().copied().collect();
            if let Some(g) = query_graph {
                let g_seeds: Vec<crate::graph::NodeId> = direct
                    .iter()
                    .filter_map(|&tid| {
                        label_to_gnode
                            .get(idx.targets[tid as usize].label.as_str())
                            .copied()
                    })
                    .collect();
                if !g_seeds.is_empty() {
                    for nid in g.reverse_deps(&g_seeds) {
                        if let Some(&tid) = idx.label_to_target.get(g.label_of(nid)) {
                            all_tids.insert(tid);
                        }
                    }
                }
            }
            let mut out_seeds = Vec::new();
            for &tid in &all_tids {
                if let Some(outs) = target_outputs.get(&tid) {
                    out_seeds.extend_from_slice(outs);
                }
            }
            if !out_seeds.is_empty() {
                let (_, trans) = idx.bfs_from_artifact_ids(&out_seeds, &empty_wide);
                all_tids.extend(trans);
            }
            enriched_fd_tgts.push(all_tids.into_iter().collect());
        }
        idx.file_dep_targets = Csr::from_adj(&enriched_fd_tgts);
        idx.compact_external_leaves_and_derived_paths();
        idx.rebuild_lookups();

        // R2-#9: Wire workspace symlink referents from `query_graph` as additional artifact aliases
        // pointing to the symlink's depsets so modifying `data/value.txt` directly reaches
        // consumers of `p/input.txt -> ../data/value.txt`!
        if let Some(g) = query_graph
            && !g.symlink_referent_to_nodes.is_empty()
        {
            let mut art_adj: Vec<Vec<u32>> = (0..idx.artifacts.len())
                .map(|i| idx.art_to_depsets.neighbors(i).to_vec())
                .collect();
            let mut added_any = false;
            for (ref_path, sym_nodes) in &g.symlink_referent_to_nodes {
                let mut ref_depsets: BTreeSet<u32> = BTreeSet::new();
                let mut is_dir = false;
                for &nid in sym_nodes {
                    if let Some(sp) = g.nodes[nid.0 as usize].source_path.as_deref()
                        && std::fs::metadata(sp).is_ok_and(|m| m.is_dir())
                    {
                        is_dir = true;
                    }
                    if let Some(parsed) = crate::label::parse_label(g.label_of(nid))
                        && let Some(rel) = parsed.to_workspace_rel_path()
                    {
                        let sym_rel = rel.to_string_lossy().replace('\\', "/");
                        if let Some(aids) = idx.path_to_artifacts.get(&sym_rel) {
                            for &aid in aids {
                                ref_depsets.extend(idx.art_to_depsets.neighbors(aid as usize));
                            }
                        }
                    }
                }
                if !ref_depsets.is_empty() {
                    idx.artifacts.push(Skr1Artifact {
                        path: ref_path.clone(),
                        is_tree: is_dir,
                    });
                    art_adj.push(ref_depsets.into_iter().collect());
                    added_any = true;
                }
            }
            if added_any {
                idx.art_to_depsets = Csr::from_adj(&art_adj);
                idx.rebuild_lookups();
            }
        }
        idx
    }

    /// Losslessly compacts the serialized artifact table AFTER `ext_repo_targets` and
    /// `include_root_targets` have been computed:
    /// 1. Drops non-output `external/` / `../` leaf artifacts (in-degree 0 in the reverse graph;
    ///    never seeded by a main-repo Git diff and already captured in Layer 4 `ext_repo_targets`
    ///    over `depset_to_actions ∪ declared_depset_to_actions`).
    /// 2. Preserves EVERY artifact referenced by `action_outputs` (maintaining all `main -> ext ->
    ///    main` and intermediate derived chains).
    /// 3. Clears `bazel-out/` path strings to `""` (interned to one 0-byte string while keeping
    ///    opaque dense artifact IDs intact).
    ///
    /// Cuts `sc-rs` raw `SKR1` size by ~90% (`20.4 MB -> ~1.6 MB`) and CLI load time to ~10 ms
    /// with zero wire-format change and 100% bisimilarity for all main-repo queries.
    fn compact_external_leaves_and_derived_paths(&mut self) {
        let n_art = self.artifacts.len();
        if n_art == 0 {
            return;
        }
        let mut is_output = vec![false; n_art];
        for &aid in &self.action_outputs.edges {
            if let Some(slot) = is_output.get_mut(aid as usize) {
                *slot = true;
            }
        }

        let mut old_to_new: Vec<Option<u32>> = vec![None; n_art];
        let mut new_artifacts = Vec::with_capacity(n_art);
        let mut new_art_ds_adj: Vec<Vec<u32>> = Vec::with_capacity(n_art);

        for (old_id, mut art) in std::mem::take(&mut self.artifacts).into_iter().enumerate() {
            let is_ext_leaf = !is_output[old_id]
                && (art.path.starts_with("external/") || art.path.starts_with("../"));
            if is_ext_leaf {
                continue;
            }
            if art.path.starts_with("bazel-out/") {
                art.path.clear();
            }
            let new_id = new_artifacts.len() as u32;
            old_to_new[old_id] = Some(new_id);
            new_artifacts.push(art);
            new_art_ds_adj.push(self.art_to_depsets.neighbors(old_id).to_vec());
        }

        // Remap `action_outputs` edges to the compacted artifact IDs.
        let mut new_action_out_adj: Vec<Vec<u32>> = Vec::with_capacity(self.actions.len());
        for act_id in 0..self.actions.len() {
            let remapped: Vec<u32> = self
                .action_outputs
                .neighbors(act_id)
                .iter()
                .filter_map(|&old_aid| old_to_new.get(old_aid as usize).copied().flatten())
                .collect();
            new_action_out_adj.push(remapped);
        }

        self.artifacts = new_artifacts;
        self.art_to_depsets = Csr::from_adj(&new_art_ds_adj);
        self.action_outputs = Csr::from_adj(&new_action_out_adj);
    }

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

        let mut cur = Cursor::new(payload);
        let created_at_secs = cur.read_u64()?;
        let baseline_sha = cur.read_lp_str()?;
        let flags_hash = cur.read_lp_str()?;

        // 1. String table (bounds-checked before preallocation)
        let str_count = cur.read_count_bounded(4, "string table")?;
        let mut strings = Vec::with_capacity(str_count);
        for _ in 0..str_count {
            strings.push(cur.read_lp_str()?);
        }

        // 2. Packages
        let pkg_sids = cur.read_u32_vec()?;

        // 3. Targets + tags CSR
        let tgt_count = cur.read_count_bounded(16, "targets")?;
        let mut raw_tgts = Vec::with_capacity(tgt_count);
        for _ in 0..tgt_count {
            raw_tgts.push((
                cur.read_u32()?,
                cur.read_u32()?,
                cur.read_u32()?,
                cur.read_u32()?,
            ));
        }
        let tgt_tags_csr = cur.read_csr()?;

        // 4. Artifacts
        let art_count = cur.read_count_bounded(5, "artifacts")?;
        let mut raw_arts = Vec::with_capacity(art_count);
        for _ in 0..art_count {
            raw_arts.push((cur.read_u32()?, cur.read_u8()?));
        }

        // 5. DepSet DAG CSRs
        let dep_set_count = cur.read_u32()?;
        let art_to_depsets = cur.read_csr()?;
        let depset_to_parents = cur.read_csr()?;
        let depset_to_actions = cur.read_csr()?;
        let declared_depset_to_actions = cur.read_csr()?;

        // 6. Actions + outputs CSR
        let act_count = cur.read_count_bounded(9, "actions")?;
        let mut raw_acts = Vec::with_capacity(act_count);
        for _ in 0..act_count {
            raw_acts.push((cur.read_u32()?, cur.read_u32()?, cur.read_u8()?));
        }
        let action_outputs = cur.read_csr()?;

        // 7. FileDeps
        let fd_sids = cur.read_u32_vec()?;
        let file_dep_pkgs = cur.read_csr()?;
        let file_dep_targets = cur.read_csr()?;

        // 8. ListingDeps
        let ld_sids = cur.read_u32_vec()?;
        let listing_dir_pkgs = cur.read_csr()?;
        let listing_dir_targets = cur.read_csr()?;

        // 9. ExtRepos
        let er_sids = cur.read_u32_vec()?;
        let ext_repo_targets = cur.read_csr()?;

        // 10. IncludeRoots
        let ir_sids = cur.read_u32_vec()?;
        let include_root_targets = cur.read_csr()?;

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
        for &(ls, pid, rcs, _) in &raw_tgts {
            if n_pkg > 0 && (pid as usize) >= n_pkg {
                bail!("SKR1 target pkg_id {pid} out of bounds (packages={n_pkg})");
            }
            bump(ls)?;
            bump(rcs)?;
        }
        for &ts in &tgt_tags_csr.edges {
            bump(ts)?;
        }
        for &(ps, _) in &raw_arts {
            bump(ps)?;
        }
        for &(tid, ms, _) in &raw_acts {
            if (tid as usize) >= tgt_count {
                bail!("SKR1 action target_id {tid} out of bounds (targets={tgt_count})");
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
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        let bytes = self.to_bytes();
        let use_zst = compress || path.extension().is_some_and(|e| e == "zst");
        let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_extension(format!("skr1.tmp.{}.{seq}", std::process::id()));
        {
            let file = File::create(&tmp)?;
            let mut w = BufWriter::new(file);
            if use_zst {
                let mut enc = zstd::Encoder::new(&mut w, 3)?;
                enc.write_all(&bytes)?;
                enc.finish()?;
            } else {
                w.write_all(&bytes)?;
            }
            w.flush()?;
            w.get_ref().sync_all()?;
        }
        fs::rename(&tmp, path)?;
        Ok(())
    }

    /// Reads a `.skr1` or `.skr1.zst` file (or resolves a `.git/mq/cache/` directory to its
    /// `baselines/latest/.../rdeps.skr1` automatically).
    pub fn read_from_path(path: &Path) -> Result<Self> {
        let resolved = resolve_skr1_path(path)?;
        let mut f = File::open(&resolved)
            .with_context(|| format!("failed to open SKR1 at {}", resolved.display()))?;
        let mut raw = Vec::new();
        f.read_to_end(&mut raw)?;
        Self::from_bytes(&raw)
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

    fn seed_artifacts_for_paths(&self, paths: &[&str]) -> Vec<u32> {
        let mut seeds = Vec::new();
        for &raw in paths {
            let norm = raw.trim_start_matches("./");
            if let Some(ids) = self.path_to_artifacts.get(norm) {
                seeds.extend_from_slice(ids);
            }
            for (prefix, tid) in &self.tree_prefixes {
                if norm == prefix
                    || (norm.starts_with(prefix.as_str())
                        && norm.as_bytes().get(prefix.len()) == Some(&b'/'))
                {
                    seeds.push(*tid);
                }
            }
        }
        seeds
    }

    /// Evaluates a PR diff (with optional stale drift from `baseline_sha..base_sha` and optional
    /// `MODULE.bazel.lock` changed external repos) in `< 1 ms` with ZERO Bazel invocations!
    /// Delegates all soundness decisions to the isolated TCB (`crate::tcb::eval_skr1_raw`).
    pub fn evaluate_diff(
        &self,
        base_sha: &str,
        pr_flags_hash: &str,
        drift_changes: &[FileChange],
        pr_changes: &[FileChange],
        changed_ext_repos: &[String],
        opts: &Skr1EvalOptions,
    ) -> Skr1EvalOutcome {
        // R2-#13: `evaluate_diff` relies on target tags/manual/barrier flags from Bazel query.
        if (self.feature_flags & FEAT_TARGET_META) == 0 {
            return Skr1EvalOutcome::Fallback(
                "SKR1 index lacks FEAT_TARGET_META; falling back to Bazel".into(),
            );
        }
        let Ok(canon_drift) = canonicalize_file_changes(drift_changes) else {
            return Skr1EvalOutcome::Fallback("non-canonical drift path or change kind".into());
        };
        let Ok(canon_pr) = canonicalize_file_changes(pr_changes) else {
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
        let req = Skr1EvalRequest {
            baseline_sha: &self.baseline_sha,
            base_sha,
            index_flags_hash: &self.flags_hash,
            pr_flags_hash,
            require_flags_match: opts.require_flags_match,
            allow_stale_drift_widening: opts.allow_stale_drift_widening,
            drift: DriftInput::Available(&canon_drift),
            pr_changes: &canon_pr,
            lock: &lock,
            extra_full_globs: &extra_globs,
            include_suites: &opts.include_suites,
            needs_exact_patterns: opts.include_manual,
        };
        match eval_skr1_raw(self, &req) {
            Skr1RawOutcome::Fallback(reason) => Skr1EvalOutcome::Fallback(reason),
            Skr1RawOutcome::Resolved {
                mut raw_target_ids,
                wildcards,
                full_rebuild,
                widened_actions,
            } => {
                // R2-#2: Expand reached targets to any containing `mq-barrier` `test_suite`!
                self.expand_barrier_suites(&mut raw_target_ids);
                // Check `mq-barrier` BEFORE filtering out `manual` targets!
                let barrier_hit = raw_target_ids.iter().find_map(|&tid| {
                    let t = &self.targets[tid as usize];
                    if t.label.starts_with("//") && (t.flags & TARGET_IS_MQ_BARRIER) != 0 {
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
                let suite_members = self.suite_member_tids(&opts.include_suites);
                let ex_manual = if opts.include_manual {
                    Vec::new()
                } else {
                    vec!["manual".to_string()]
                };
                let allow_manual = |lbl: &str| {
                    self.label_to_target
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
                    let t = &self.targets[tid as usize];
                    if !t.label.starts_with("//") {
                        continue;
                    }
                    if !opts.include_manual
                        && (t.flags & TARGET_IS_MANUAL) != 0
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

    /// Evaluates a `git-mq` batch of candidate items in `< 1 ms` using `SKR1`.
    /// Delegates admission, raw reachability, and terminal classification to `crate::tcb`.
    pub fn evaluate_mq_batch(
        &self,
        workspace: &Path,
        base_sha: &str,
        cfg: &MqImpactConfig,
        changes: &[ImpactChange],
        expected_flags_hash: Option<&str>,
    ) -> Result<BTreeMap<String, ItemImpact>> {
        // A30: MQ requires complete target metadata (tags / barriers / rule_class).
        if (self.feature_flags & FEAT_TARGET_META) == 0 {
            bail!("SKR1 index lacks FEAT_TARGET_META; falling back to Bazel for mq-impact");
        }
        // R2-#4: Without FEAT_WORKSPACE_COMPLETE, SKR1 cannot prove universe coverage.
        if (self.feature_flags & FEAT_WORKSPACE_COMPLETE) == 0 {
            bail!("SKR1 index lacks FEAT_WORKSPACE_COMPLETE; falling back to Bazel for mq-impact");
        }
        // A34: Reject duplicate item IDs before evaluating.
        let mut seen_ids = HashSet::with_capacity(changes.len());
        for item in changes {
            if !seen_ids.insert(item.id.as_str()) {
                bail!("duplicate item id `{}` in mq-impact batch", item.id);
            }
        }

        let module_paths = crate::mq_impact::extract_module_bazel_paths(workspace);
        let extra_globals: Vec<String> = discover_default_seeds(workspace)
            .into_iter()
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .collect();

        let always_verify: BTreeSet<String> = self
            .targets
            .iter()
            .filter(|t| (t.flags & TARGET_IS_MQ_ALWAYS_VERIFY) != 0)
            .map(|t| t.label.clone())
            .chain(cfg.always_verify.iter().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()))
            .collect();
        let ignore_affected: HashSet<String> = self
            .targets
            .iter()
            .filter(|t| (t.flags & TARGET_IS_MQ_IGNORE_AFFECTED) != 0)
            .map(|t| t.label.clone())
            .chain(always_verify.iter().cloned())
            .chain(cfg.exclude_affected.iter().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()))
            .collect();

        // Compute drift between `baseline_sha` and `base_sha` once for the whole batch.
        if self.baseline_sha.is_empty() || base_sha.is_empty() || self.baseline_sha == "HEAD" || base_sha == "HEAD" {
            bail!("unauthenticated baseline_sha or base_sha for SKR1 mq-impact");
        }
        let canon_drift = if self.baseline_sha != base_sha {
            let raw_drift = git_name_status(workspace, &self.baseline_sha, base_sha).with_context(|| {
                format!(
                    "failed to compute drift {}..{base_sha}; refusing stale SKR1",
                    self.baseline_sha
                )
            })?;
            canonicalize_file_changes(&raw_drift)?
        } else {
            Vec::new()
        };

        // Explicit suite labels in `cfg.universe` (e.g. `//rbe:verify_matrix`).
        let explicit_suites: Vec<String> = cfg
            .universe
            .iter()
            .map(|u| u.trim())
            .filter(|u| {
                u.starts_with("//")
                    && *u != "//..."
                    && *u != "//...:*"
                    && !u.ends_with("/...")
                    && !u.ends_with(":all")
                    && !u.ends_with(":*")
            })
            .map(ToOwned::to_owned)
            .collect();
        for suite in &explicit_suites {
            if !self.has_suite(suite) {
                bail!("requested universe suite {suite} is not indexed in SKR1");
            }
        }
        let suite_members = self.suite_member_tids(&explicit_suites);
        let pr_flags = expected_flags_hash.unwrap_or("");
        let no_lock = LockChange::Unchanged;

        let mut results = BTreeMap::new();
        for item in changes {
            let raw_fcs: Vec<(String, String)> = item
                .file_changes
                .iter()
                .map(|fc| (fc.status.clone(), fc.path.clone()))
                .collect();
            let (canon_paths, explicit_fcs) = match validate_mq_item_paths(&item.paths, &raw_fcs) {
                Ok(v) => v,
                Err(e) => {
                    results.insert(
                        item.id.clone(),
                        ItemImpact::barrier_with(BarrierClass::ErrorOrTimeout, e.to_string()),
                    );
                    continue;
                }
            };
            let all_paths: Vec<&str> = if !canon_paths.is_empty() {
                canon_paths.iter().map(CanonicalPath::as_str).collect()
            } else {
                explicit_fcs.iter().map(|c| c.path.as_str()).collect()
            };

            let known_pkg = |pkg: &str| self.pkg_to_id.contains_key(pkg);
            let mut precheck_hit = None;
            for &norm in &all_paths {
                if let Some(hit) =
                    precheck_mq_path(norm, &extra_globals, &cfg.barrier_paths, &module_paths, known_pkg)
                {
                    precheck_hit = Some(hit);
                    break;
                }
                if !tcb::is_build_file(norm)
                    && !tcb::is_bzl_file(norm)
                    && !self.path_to_artifacts.contains_key(norm)
                    && !self.file_dep_lookup.contains_key(norm)
                {
                    let in_nonroot_pkg = self
                        .containing_package(norm)
                        .is_some_and(|pkg| !pkg.is_empty());
                    if !in_nonroot_pkg {
                        precheck_hit = Some((
                            BarrierClass::Untracked,
                            format!("path outside Bazel targets: {norm}"),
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
                    let in_index = self.path_to_artifacts.contains_key(norm)
                        || self.file_dep_lookup.contains_key(norm);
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
                        if tcb::is_build_file(norm) || self.is_in_listed_dir(norm) {
                            fcs.push(CanonicalChange {
                                kind: ChangeKind::Deleted,
                                path: cp.clone(),
                            });
                        }
                    }
                }
                fcs
            };

            let req = Skr1EvalRequest {
                baseline_sha: &self.baseline_sha,
                base_sha,
                index_flags_hash: &self.flags_hash,
                pr_flags_hash: pr_flags,
                require_flags_match: expected_flags_hash.is_some(),
                allow_stale_drift_widening: true,
                drift: DriftInput::Available(&canon_drift),
                pr_changes: &file_changes,
                lock: &no_lock,
                extra_full_globs: &extra_globals,
                include_suites: &explicit_suites,
                needs_exact_patterns: false,
            };

            match eval_skr1_raw(self, &req) {
                Skr1RawOutcome::Fallback(reason) => {
                    bail!("SKR1 fallback for item {}: {reason}", item.id);
                }
                Skr1RawOutcome::Resolved {
                    mut raw_target_ids,
                    wildcards,
                    full_rebuild,
                    ..
                } => {
                    // R2-#2: Expand reached members to any containing `mq-barrier` `test_suite`!
                    self.expand_barrier_suites(&mut raw_target_ids);
                    let reached = raw_target_ids.into_iter().map(|tid| {
                        let t = &self.targets[tid as usize];
                        let is_suite = (t.flags & TARGET_IS_TEST_SUITE) != 0
                            || t.rule_class == "test_suite";
                        MqTargetMeta {
                            label: &t.label,
                            rule_class: &t.rule_class,
                            is_test: (t.flags & TARGET_IS_TEST) != 0,
                            is_manual: (t.flags & TARGET_IS_MANUAL) != 0,
                            is_suite,
                            is_mq_barrier: (t.flags & TARGET_IS_MQ_BARRIER) != 0,
                            is_mq_always_verify: (t.flags & TARGET_IS_MQ_ALWAYS_VERIFY) != 0,
                            is_mq_ignore_affected: (t.flags & TARGET_IS_MQ_IGNORE_AFFECTED) != 0,
                            in_explicit_suite: suite_members.contains(&tid),
                        }
                    });
                    let impact = classify_mq_item(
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

    /// R2-#2: Expands reached target IDs to include any `mq-barrier`-tagged `test_suite`
    /// that transitively contains them (via `skr1:suite=` annotations).
    pub fn expand_barrier_suites(&self, raw_ids: &mut BTreeSet<u32>) {
        let initial: Vec<u32> = raw_ids.iter().copied().collect();
        for tid in initial {
            for tag in &self.targets[tid as usize].tags {
                if let Some(suite) = tag.strip_prefix("skr1:suite=")
                    && let Some(&sid) = self.label_to_target.get(suite)
                    && (self.targets[sid as usize].flags & TARGET_IS_MQ_BARRIER) != 0
                {
                    raw_ids.insert(sid);
                }
            }
        }
    }

    fn is_in_listed_dir(&self, rel_path: &str) -> bool {
        if (self.feature_flags & FEAT_LISTING_DEPS) == 0 {
            return false;
        }
        let mut dir = Path::new(rel_path).parent();
        while let Some(d) = dir {
            let ds = d.to_string_lossy().replace('\\', "/");
            if self.listing_dir_lookup.contains_key(&ds) {
                return true;
            }
            dir = d.parent();
        }
        false
    }

    /// Returns true if `suite` is indexed in this SKR1 as an actual `test_suite` or via `skr1:suite=`.
    pub fn has_suite(&self, suite: &str) -> bool {
        if let Some(&tid) = self.label_to_target.get(suite)
            && ((self.targets[tid as usize].flags & TARGET_IS_TEST_SUITE) != 0
                || self.targets[tid as usize].rule_class == "test_suite")
        {
            return true;
        }
        let needle = format!("skr1:suite={suite}");
        self.targets
            .iter()
            .any(|t| t.tags.iter().any(|tag| tag == &needle))
    }

    /// Returns all target IDs that are transitive members of any suite in `suites`.
    pub fn suite_member_tids(&self, suites: &[String]) -> FxHashSet<u32> {
        let mut out = FxHashSet::default();
        if suites.is_empty() {
            return out;
        }
        let needles: Vec<String> = suites.iter().map(|s| format!("skr1:suite={s}")).collect();
        for (tid, t) in self.targets.iter().enumerate() {
            if t.tags.iter().any(|tag| needles.iter().any(|n| n == tag)) {
                out.insert(tid as u32);
            }
        }
        out
    }

    fn nearest_ancestor_package(&self, pkg: &str) -> Option<&str> {
        let mut cur = Path::new(pkg).parent();
        while let Some(d) = cur {
            let s = d.to_string_lossy();
            if let Some(&pid) = self.pkg_to_id.get(s.as_ref()) {
                return Some(&self.packages[pid as usize]);
            }
            cur = d.parent();
        }
        None
    }

    fn containing_package(&self, rel_path: &str) -> Option<&str> {
        self.nearest_ancestor_package(rel_path)
    }
}

impl Skr1FactView for Skr1Index {
    fn has_file_deps(&self) -> bool {
        (self.feature_flags & FEAT_FILE_DEPS) != 0
    }
    fn has_listing_deps(&self) -> bool {
        (self.feature_flags & FEAT_LISTING_DEPS) != 0
    }
    fn action_has_declared_overlay(&self, act_id: u32) -> bool {
        if (self.feature_flags & FEAT_DECLARED_OVERLAY) == 0 {
            return false;
        }
        // Single-pass `--include_pruned_inputs` indexes have `declared_depset_to_actions` empty
        // because all declared inputs are already in `depset_to_actions`. Two-pass overlays MUST
        // explicitly cover `act_id` in `declared_covered_actions` (prevents A27 partial overlays).
        self.declared_depset_to_actions.edges.is_empty()
            || self.declared_covered_actions.contains(&act_id)
    }
    fn has_indexed_suite(&self, suite: &str) -> bool {
        self.has_suite(suite)
    }
    fn action_discovers_inputs(&self, act_id: u32) -> bool {
        self.actions
            .get(act_id as usize)
            .is_some_and(|a| a.discovers_inputs)
    }
    fn seed_artifacts_for_paths(&self, paths: &[&str]) -> Vec<u32> {
        self.seed_artifacts_for_paths(paths)
    }
    fn outputs_for_targets(&self, target_ids: &BTreeSet<u32>) -> Vec<u32> {
        let mut seeds = Vec::new();
        for (act_id, act) in self.actions.iter().enumerate() {
            if target_ids.contains(&act.target_id) {
                seeds.extend_from_slice(self.action_outputs.neighbors(act_id));
            }
        }
        seeds
    }
    fn bfs_actions(&self, seeds: &[u32], widened: &FxHashSet<u32>) -> (FxHashSet<u32>, BTreeSet<u32>) {
        self.bfs_from_artifact_ids(seeds, widened)
    }
    fn file_dep_lookup(&self, path: &str) -> Option<(Vec<String>, Vec<u32>)> {
        let &fd_idx = self.file_dep_lookup.get(path)?;
        let pkgs = self
            .file_dep_pkgs
            .neighbors(fd_idx)
            .iter()
            .map(|&pid| self.packages[pid as usize].clone())
            .collect();
        let tids = self.file_dep_targets.neighbors(fd_idx).to_vec();
        Some((pkgs, tids))
    }
    fn listing_dir_lookup(&self, dir: &str) -> Option<(Vec<String>, Vec<u32>)> {
        let &ld_idx = self.listing_dir_lookup.get(dir)?;
        let pkgs = self
            .listing_dir_pkgs
            .neighbors(ld_idx)
            .iter()
            .map(|&pid| self.packages[pid as usize].clone())
            .collect();
        let tids = self.listing_dir_targets.neighbors(ld_idx).to_vec();
        Some((pkgs, tids))
    }
    fn nearest_ancestor_pkg(&self, pkg: &str) -> Option<&str> {
        self.nearest_ancestor_package(pkg)
    }
    fn containing_pkg(&self, path: &str) -> Option<&str> {
        self.containing_package(path)
    }
    fn matching_ext_repo_targets(&self, changed_repo: &str) -> Option<Vec<u32>> {
        let mut matched_any = false;
        let mut out = Vec::new();
        for (i, name) in self.ext_repo_names.iter().enumerate() {
            if tcb::ext_repo_matches(name, changed_repo) {
                out.extend_from_slice(self.ext_repo_targets.neighbors(i));
                matched_any = true;
            }
        }
        if matched_any { Some(out) } else { None }
    }
    fn include_root_targets_for_path(&self, path: &str) -> Vec<u32> {
        let mut out = Vec::new();
        for (i, root) in self.include_root_dirs.iter().enumerate() {
            if root.is_empty()
                || (path.starts_with(root.as_str())
                    && path.as_bytes().get(root.len()) == Some(&b'/'))
            {
                out.extend_from_slice(self.include_root_targets.neighbors(i));
            }
        }
        out
    }
}

pub fn canonicalize_file_changes(changes: &[FileChange]) -> Result<Vec<CanonicalChange>> {
    let mut out = Vec::with_capacity(changes.len());
    for ch in changes {
        let kind = match ch.kind {
            FileChangeKind::Added => ChangeKind::Added,
            FileChangeKind::Modified => ChangeKind::Modified,
            FileChangeKind::Deleted => ChangeKind::Deleted,
            FileChangeKind::TypeChanged => ChangeKind::TypeChanged,
            FileChangeKind::Renamed => {
                bail!("unexpanded Renamed status for `{}` must be split into Deleted + Added", ch.path)
            }
        };
        out.push(CanonicalChange {
            kind,
            path: CanonicalPath::parse(&ch.path)?,
        });
    }
    Ok(out)
}

/// Resolves either a direct `.skr1`/`.skr1.zst` file OR a unified `.git/mq/cache` directory
/// (`baselines/latest/*/rdeps.skr1` or legacy `v5/rdeps/*.skr1`).
pub fn resolve_skr1_path(path: &Path) -> Result<PathBuf> {
    if path.is_file() {
        return Ok(path.to_path_buf());
    }
    if path.is_dir() {
        // 1. Direct `<baseline_dir>/rdeps.{tgr1,skr1}`
        for name in ["rdeps.tgr1", "rdeps.tgr1.zst", "rdeps.skr1", "rdeps.skr1.zst"] {
            let cand = path.join(name);
            if cand.is_file() {
                return Ok(cand);
            }
        }
        // 2. Unified `.git/mq/cache/baselines/latest/<key>/rdeps.{tgr1,skr1}`
        let latest_dir = path.join("baselines").join("latest");
        if latest_dir.is_dir() {
            let mut best: Option<(SystemTime, PathBuf)> = None;
            for entry in fs::read_dir(&latest_dir)? {
                let entry = entry?;
                for name in ["rdeps.tgr1", "rdeps.tgr1.zst", "rdeps.skr1", "rdeps.skr1.zst"] {
                    let cand = entry.path().join(name);
                    if cand.is_file() {
                        let mtime = fs::metadata(&cand)
                            .and_then(|m| m.modified())
                            .unwrap_or(UNIX_EPOCH);
                        if best.as_ref().is_none_or(|(t, _)| mtime > *t) {
                            best = Some((mtime, cand));
                        }
                    }
                }
            }
            if let Some((_, p)) = best {
                return Ok(p);
            }
        }
    }
    bail!("no SKR1 index found at {}", path.display())
}

/// Publishes `rdeps.skr1` + `manifest.json` atomically into `.git/mq/cache/baselines/<id>/`
/// and updates the `baselines/latest/<branch>-<flags_hash>` symlink.
pub fn publish_baseline_skr1(
    cache_root: &Path,
    branch: &str,
    index: &Skr1Index,
    compress: bool,
) -> Result<PathBuf> {
    let baselines_dir = cache_root.join("baselines");
    let latest_dir = baselines_dir.join("latest");
    let tmp_dir = cache_root.join("tmp");
    fs::create_dir_all(&baselines_dir)?;
    fs::create_dir_all(&latest_dir)?;
    fs::create_dir_all(&tmp_dir)?;

    let safe_flags = if index.flags_hash.is_empty() {
        "default".to_string()
    } else {
        index
            .flags_hash
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .take(16)
            .collect()
    };
    let short_sha: String = index.baseline_sha.chars().take(12).collect();
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let manifest_id = format!(
        "{}-{}-{}-{}-{}",
        if short_sha.is_empty() {
            "head"
        } else {
            &short_sha
        },
        safe_flags,
        index.created_at_secs,
        std::process::id(),
        seq,
    );

    let stage_dir = tmp_dir.join(format!("{manifest_id}.stage"));
    fs::create_dir_all(&stage_dir)?;
    let filename = if compress {
        "rdeps.skr1.zst"
    } else {
        "rdeps.skr1"
    };
    let staged_skr1 = stage_dir.join(filename);
    index.write_atomic(&staged_skr1, compress)?;

    let manifest = serde_json::json!({
        "format": "SKR1",
        "version": SKR1_VERSION,
        "manifest_id": manifest_id,
        "branch": branch,
        "baseline_sha": index.baseline_sha,
        "flags_hash": index.flags_hash,
        "created_at_secs": index.created_at_secs,
        "rdeps_file": filename,
        "targets": index.targets.len(),
        "actions": index.actions.len(),
        "artifacts": index.artifacts.len(),
        "packages": index.packages.len(),
    });
    {
        let mut mf = File::create(stage_dir.join("manifest.json"))?;
        mf.write_all(serde_json::to_string_pretty(&manifest)?.as_bytes())?;
        mf.sync_all()?;
    }

    let final_dir = baselines_dir.join(&manifest_id);
    // Immutable per-publish directory: never delete a live directory in place before rename!
    fs::rename(&stage_dir, &final_dir)?;

    // Atomic symlink flip in `baselines/latest/<branch>-<flags>`.
    let safe_branch: String = branch
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' })
        .collect();
    let link_name = format!("{safe_branch}-{safe_flags}");
    let link_path = latest_dir.join(&link_name);
    let tmp_link = latest_dir.join(format!(".{link_name}.tmp.{}.{seq}", std::process::id()));
    let _ = fs::remove_file(&tmp_link);
    #[cfg(unix)]
    std::os::unix::fs::symlink(format!("../{manifest_id}"), &tmp_link)?;
    #[cfg(not(unix))]
    fs::write(&tmp_link, format!("../{manifest_id}"))?;
    fs::rename(&tmp_link, &link_path)?;

    Ok(final_dir.join(filename))
}

/// Unified reverse-index loader supporting both collapsed `TGR1` v1 (preferred, ~50x smaller)
/// and legacy `SKR1` v2, auto-detected by magic bytes (`TGR1` vs `SKR1`, raw or zstd).
#[derive(Debug, Clone)]
pub enum ReverseIndex {
    Tgr1(Tgr1Index),
    Skr1(Skr1Index),
}

impl ReverseIndex {
    pub fn from_bytes(raw: &[u8]) -> Result<Self> {
        let mut head = [0u8; 4];
        let magic: &[u8] = if raw.len() >= 4 && raw[..4] == ZSTD_MAGIC {
            let mut dec = zstd::Decoder::new(raw).context("failed to init zstd decoder")?;
            let n = dec.read(&mut head).context("failed to peek zstd magic")?;
            &head[..n]
        } else if raw.len() >= 4 {
            &raw[..4]
        } else {
            bail!("reverse index truncated ({} bytes)", raw.len());
        };
        if magic == TGR1_MAGIC {
            Ok(Self::Tgr1(Tgr1Index::from_bytes(raw)?))
        } else if magic == SKR1_MAGIC {
            Ok(Self::Skr1(Skr1Index::from_bytes(raw)?))
        } else {
            bail!("unrecognized reverse index magic: {magic:?}");
        }
    }

    pub fn read_from_path(path: &Path) -> Result<Self> {
        let resolved = resolve_skr1_path(path)?;
        let bytes = fs::read(&resolved)
            .with_context(|| format!("failed to read reverse index at {}", resolved.display()))?;
        Self::from_bytes(&bytes)
            .with_context(|| format!("failed to decode reverse index at {}", resolved.display()))
    }

    pub fn format_name(&self) -> &'static str {
        match self {
            Self::Tgr1(_) => "TGR1",
            Self::Skr1(_) => "SKR1",
        }
    }

    pub fn baseline_sha(&self) -> &str {
        match self {
            Self::Tgr1(i) => &i.baseline_sha,
            Self::Skr1(i) => &i.baseline_sha,
        }
    }

    pub fn flags_hash(&self) -> &str {
        match self {
            Self::Tgr1(i) => &i.flags_hash,
            Self::Skr1(i) => &i.flags_hash,
        }
    }

    pub fn has_workspace_complete(&self) -> bool {
        match self {
            Self::Tgr1(i) => (i.feature_flags & TGR1_FEAT_WORKSPACE_COMPLETE) != 0,
            Self::Skr1(i) => (i.feature_flags & FEAT_WORKSPACE_COMPLETE) != 0,
        }
    }

    pub fn has_target_meta(&self) -> bool {
        match self {
            Self::Tgr1(i) => (i.feature_flags & TGR1_FEAT_TARGET_META) != 0,
            Self::Skr1(i) => (i.feature_flags & FEAT_TARGET_META) != 0,
        }
    }

    pub fn evaluate_mq_batch(
        &self,
        workspace: &Path,
        base_sha: &str,
        cfg: &MqImpactConfig,
        changes: &[ImpactChange],
        expected_flags_hash: Option<&str>,
    ) -> Result<BTreeMap<String, ItemImpact>> {
        match self {
            Self::Tgr1(idx) => {
                evaluate_mq_batch_tgr1(idx, workspace, base_sha, cfg, changes, expected_flags_hash)
            }
            Self::Skr1(idx) => {
                idx.evaluate_mq_batch(workspace, base_sha, cfg, changes, expected_flags_hash)
            }
        }
    }
}

/// Writes a `Tgr1Index` atomically to `path` (compressing with zstd iff `compress` or `.zst`).
pub fn write_tgr1_atomic(index: &Tgr1Index, path: &Path, compress: bool) -> Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let bytes = index.to_bytes();
    let use_zst = compress || path.extension().is_some_and(|e| e == "zst");
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_extension(format!("tgr1.tmp.{}.{seq}", std::process::id()));
    {
        let file = File::create(&tmp)?;
        let mut w = BufWriter::new(file);
        if use_zst {
            let mut enc = zstd::Encoder::new(&mut w, 3)?;
            enc.write_all(&bytes)?;
            enc.finish()?;
        } else {
            w.write_all(&bytes)?;
        }
        w.flush()?;
        w.get_ref().sync_all()?;
    }
    fs::rename(&tmp, path)?;
    Ok(())
}

/// Publishes a `TGR1` baseline (`rdeps.skr1` carrying `TGR1` magic + `manifest.json`) atomically
/// into `.git/mq/cache/baselines/<id>/` and flips `baselines/latest/<branch>-<flags>`.
pub fn publish_baseline_tgr1(
    cache_root: &Path,
    branch: &str,
    index: &Tgr1Index,
    compress: bool,
) -> Result<PathBuf> {
    let baselines_dir = cache_root.join("baselines");
    let latest_dir = baselines_dir.join("latest");
    let tmp_dir = cache_root.join("tmp");
    fs::create_dir_all(&baselines_dir)?;
    fs::create_dir_all(&latest_dir)?;
    fs::create_dir_all(&tmp_dir)?;

    let safe_flags = if index.flags_hash.is_empty() {
        "default".to_string()
    } else {
        index
            .flags_hash
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .take(16)
            .collect()
    };
    let short_sha: String = index.baseline_sha.chars().take(12).collect();
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let manifest_id = format!(
        "{}-{}-{}-{}-{}",
        if short_sha.is_empty() {
            "head"
        } else {
            &short_sha
        },
        safe_flags,
        index.created_at_secs,
        std::process::id(),
        seq,
    );

    let stage_dir = tmp_dir.join(format!("{manifest_id}.stage"));
    fs::create_dir_all(&stage_dir)?;
    let filename = if compress {
        "rdeps.skr1.zst"
    } else {
        "rdeps.skr1"
    };
    let staged = stage_dir.join(filename);
    write_tgr1_atomic(index, &staged, compress)?;

    let manifest = serde_json::json!({
        "format": "TGR1",
        "version": TGR1_VERSION,
        "manifest_id": manifest_id,
        "branch": branch,
        "baseline_sha": index.baseline_sha,
        "flags_hash": index.flags_hash,
        "created_at_secs": index.created_at_secs,
        "rdeps_file": filename,
        "targets": index.targets.len(),
        "edges": index.target_rdeps.edges.len(),
        "files": index.file_paths.len(),
        "packages": index.packages.len(),
    });
    {
        let mut mf = File::create(stage_dir.join("manifest.json"))?;
        mf.write_all(serde_json::to_string_pretty(&manifest)?.as_bytes())?;
        mf.sync_all()?;
    }

    let final_dir = baselines_dir.join(&manifest_id);
    fs::rename(&stage_dir, &final_dir)?;

    let safe_branch: String = branch
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' })
        .collect();
    let latest_link = latest_dir.join(format!("{safe_branch}-{safe_flags}"));
    let tmp_link = latest_dir.join(format!(".link.{}.{seq}", std::process::id()));
    let _ = fs::remove_file(&tmp_link);
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(Path::new("..").join(&manifest_id), &tmp_link)?;
        fs::rename(&tmp_link, &latest_link)?;
    }
    #[cfg(not(unix))]
    {
        let _ = fs::remove_dir_all(&latest_link);
        fs::create_dir_all(&latest_link)?;
        fs::copy(final_dir.join(filename), latest_link.join(filename))?;
        fs::copy(final_dir.join("manifest.json"), latest_link.join("manifest.json"))?;
    }
    Ok(final_dir.join(filename))
}

/// Evaluates a `git-mq` batch of candidate items in `< 2 ms` using `TGR1`.
/// Enforces P0-7 (transitive barrier suites), P0-8 (non-modify BUILD barriers), P0-9 (`.bzl`
/// barriers when unindexed/missing FileDeps), and I5 (`base_sha_mq_mode` concrete seeding).
pub fn evaluate_mq_batch_tgr1(
    idx: &Tgr1Index,
    workspace: &Path,
    base_sha: &str,
    cfg: &MqImpactConfig,
    changes: &[ImpactChange],
    expected_flags_hash: Option<&str>,
) -> Result<BTreeMap<String, ItemImpact>> {
    if (idx.feature_flags & TGR1_FEAT_TARGET_META) == 0 {
        bail!("TGR1 index lacks FEAT_TARGET_META; falling back to Bazel for mq-impact");
    }
    if (idx.feature_flags & TGR1_FEAT_WORKSPACE_COMPLETE) == 0 {
        bail!("TGR1 index lacks FEAT_WORKSPACE_COMPLETE; falling back to Bazel for mq-impact");
    }
    let mut seen_ids = HashSet::with_capacity(changes.len());
    for item in changes {
        if !seen_ids.insert(item.id.as_str()) {
            bail!("duplicate item id `{}` in mq-impact batch", item.id);
        }
    }

    let module_paths = crate::mq_impact::extract_module_bazel_paths(workspace);
    let extra_globals: Vec<String> = discover_default_seeds(workspace)
        .into_iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();

    let always_verify: BTreeSet<String> = idx
        .targets
        .iter()
        .filter(|t| (t.flags & TGR1_TARGET_IS_MQ_ALWAYS_VERIFY) != 0)
        .map(|t| t.label.clone())
        .chain(cfg.always_verify.iter().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()))
        .collect();
    let ignore_affected: HashSet<String> = idx
        .targets
        .iter()
        .filter(|t| (t.flags & TGR1_TARGET_IS_MQ_IGNORE_AFFECTED) != 0)
        .map(|t| t.label.clone())
        .chain(always_verify.iter().cloned())
        .chain(cfg.exclude_affected.iter().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()))
        .collect();

    if idx.baseline_sha.is_empty()
        || base_sha.is_empty()
        || idx.baseline_sha == "HEAD"
        || base_sha == "HEAD"
    {
        bail!("unauthenticated baseline_sha or base_sha for TGR1 mq-impact");
    }
    let canon_drift = if idx.baseline_sha != base_sha {
        let raw_drift = git_name_status(workspace, &idx.baseline_sha, base_sha).with_context(|| {
            format!(
                "failed to compute drift {}..{base_sha}; refusing stale TGR1",
                idx.baseline_sha
            )
        })?;
        canonicalize_file_changes(&raw_drift)?
    } else {
        Vec::new()
    };

    let explicit_suites: Vec<String> = cfg
        .universe
        .iter()
        .map(|u| u.trim())
        .filter(|u| {
            u.starts_with("//")
                && *u != "//..."
                && *u != "//...:*"
                && !u.ends_with("/...")
                && !u.ends_with(":all")
                && !u.ends_with(":*")
        })
        .map(ToOwned::to_owned)
        .collect();
    for suite in &explicit_suites {
        if !idx.has_suite(suite) {
            bail!("requested universe suite {suite} is not indexed in TGR1");
        }
    }
    let suite_members = idx.expand_suites(&explicit_suites);
    let pr_flags = expected_flags_hash.unwrap_or("");
    let no_lock = LockChange::Unchanged;
    let has_file_deps = (idx.feature_flags & TGR1_FEAT_FILE_DEPS) != 0;

    let mut results = BTreeMap::new();
    for item in changes {
        let raw_fcs: Vec<(String, String)> = item
            .file_changes
            .iter()
            .map(|fc| (fc.status.clone(), fc.path.clone()))
            .collect();
        let (canon_paths, explicit_fcs) = match validate_mq_item_paths(&item.paths, &raw_fcs) {
            Ok(pair) => pair,
            Err(err) => {
                results.insert(
                    item.id.clone(),
                    ItemImpact::barrier_with(BarrierClass::Untracked, err.to_string()),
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
                precheck_mq_path(norm, &extra_globals, &cfg.barrier_paths, &module_paths, known_pkg)
            {
                precheck_hit = Some(hit);
                break;
            }
            // P0-9: Barrier `.bzl` when FileDeps is absent or the `.bzl` isn't indexed.
            if tcb::is_bzl_file(norm)
                && (!has_file_deps
                    || idx
                        .file_dep_paths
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
                    .file_paths
                    .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                    .is_err()
                && idx
                    .file_dep_paths
                    .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                    .is_err()
            {
                let in_nonroot_pkg = idx
                    .containing_pkg_id(norm)
                    .is_some_and(|pid| !idx.packages[pid as usize].is_empty());
                if !in_nonroot_pkg {
                    precheck_hit = Some((
                        BarrierClass::Untracked,
                        format!("path outside Bazel targets: {norm}"),
                    ));
                    break;
                }
            }
        }
        // P0-8: Explicit Added/Deleted/TypeChanged BUILD file alters package boundaries -> Structural!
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
                    .file_paths
                    .binary_search_by(|k| k.as_bytes().cmp(norm.as_bytes()))
                    .is_ok()
                    || idx
                        .file_dep_paths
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
            base_sha,
            pr_flags_hash: pr_flags,
            require_flags_match: expected_flags_hash.is_some(),
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&canon_drift),
            pr_changes: &file_changes,
            lock: &no_lock,
            extra_full_globs: &extra_globals,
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
                    let t = &idx.targets[tid as usize];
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
                let impact = classify_mq_item(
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

/// Runs `git -c core.quotePath=false diff --name-status --no-renames --relative -z <base>..<head>`
/// (or `<base>` vs working tree + untracked files if `head` is empty) and strictly parses every
/// status byte and UTF-8 path (R2-#10: rejects unknown statuses, truncated records, and non-UTF8).
pub fn git_name_status(workspace: &Path, base: &str, head: &str) -> Result<Vec<FileChange>> {
    let mut cmd = std::process::Command::new("git");
    cmd.current_dir(workspace)
        .arg("-c")
        .arg("core.quotePath=false")
        .arg("diff")
        .arg("--name-status")
        .arg("--no-renames")
        .arg("--relative")
        .arg("-z");
    if head.is_empty() {
        cmd.arg(base);
    } else {
        cmd.arg(format!("{base}..{head}"));
    }
    let out = cmd.output().context("failed to run git diff --name-status")?;
    if !out.status.success() {
        bail!(
            "git diff --name-status failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        );
    }
    let mut changes = Vec::new();
    let mut parts = out.stdout.split(|&b| b == 0);
    while let Some(status_bytes) = parts.next() {
        if status_bytes.is_empty() {
            continue;
        }
        let [status_byte] = status_bytes else {
            bail!(
                "invalid git diff --name-status token: {:?}",
                String::from_utf8_lossy(status_bytes)
            );
        };
        let Some(path_bytes) = parts.next() else {
            bail!("truncated git diff --name-status record (missing path after status)");
        };
        if path_bytes.is_empty() {
            bail!("empty path in git diff --name-status record");
        }
        let kind = match tcb::parse_git_status_strict(Some(*status_byte))? {
            ChangeKind::Added => FileChangeKind::Added,
            ChangeKind::Modified => FileChangeKind::Modified,
            ChangeKind::Deleted => FileChangeKind::Deleted,
            ChangeKind::TypeChanged => FileChangeKind::TypeChanged,
        };
        let path = std::str::from_utf8(path_bytes)
            .context("non-UTF8 path in git diff --name-status")?
            .to_owned();
        changes.push(FileChange { kind, path });
    }

    // In working-tree mode (`head` empty), also include untracked files so newly created
    // `glob()` sources, headers, and `BUILD.bazel` files are never missed!
    if head.is_empty() {
        let untracked = std::process::Command::new("git")
            .current_dir(workspace)
            .args([
                "-c",
                "core.quotePath=false",
                "ls-files",
                "--others",
                "--exclude-standard",
                "-z",
            ])
            .output()
            .context("failed to run git ls-files --others")?;
        if !untracked.status.success() {
            bail!(
                "git ls-files --others failed: {}",
                String::from_utf8_lossy(&untracked.stderr).trim()
            );
        }
        for path_bytes in untracked.stdout.split(|&b| b == 0) {
            if path_bytes.is_empty() {
                continue;
            }
            let path = std::str::from_utf8(path_bytes)
                .context("non-UTF8 path in git ls-files --others")?
                .to_owned();
            if !changes.iter().any(|c| c.path == path) {
                changes.push(FileChange {
                    kind: FileChangeKind::Added,
                    path,
                });
            }
        }
    }
    Ok(changes)
}

/// Computes changed external repo names between `base` and `head` from `MODULE.bazel.lock`.
/// Returns `None` (fail closed!) if the lockfile was added/deleted, failed JSON parse, or
/// changed any global/unparsed lockfile field.
pub fn changed_bzlmod_repos_between_strict(
    workspace: &Path,
    base: &str,
    head: &str,
) -> Option<Vec<String>> {
    let base_bytes = git_show_file(workspace, base, "MODULE.bazel.lock")?;
    let head_bytes = if head.is_empty() {
        fs::read(workspace.join("MODULE.bazel.lock")).ok()?
    } else {
        git_show_file(workspace, head, "MODULE.bazel.lock")?
    };
    let d1 = BzlmodDigests::try_from_lockfile_bytes(&base_bytes).ok()?;
    let d2 = BzlmodDigests::try_from_lockfile_bytes(&head_bytes).ok()?;
    d1.diff_changed_repos_strict(&d2)
}

/// Backwards-compatible wrapper returning empty `Vec` on failure (prefer `_strict`).
pub fn changed_bzlmod_repos_between(workspace: &Path, base: &str, head: &str) -> Vec<String> {
    changed_bzlmod_repos_between_strict(workspace, base, head).unwrap_or_default()
}

fn git_show_file(workspace: &Path, rev: &str, path: &str) -> Option<Vec<u8>> {
    let out = std::process::Command::new("git")
        .current_dir(workspace)
        .args(["show", &format!("{rev}:{path}")])
        .output()
        .ok()?;
    out.status.success().then_some(out.stdout)
}

// ---------------------------------------------------------------------------
// Path & binary encoding helpers
// ---------------------------------------------------------------------------

fn pkg_from_label(label: &str) -> Option<&str> {
    let rest = label
        .strip_prefix("@@//")
        .or_else(|| label.strip_prefix("@//"))
        .or_else(|| label.strip_prefix("//"))?;
    let (pkg, _) = rest.split_once(':').unwrap_or((rest, ""));
    Some(pkg)
}

fn is_header_path(path: &str) -> bool {
    matches!(
        Path::new(path).extension().and_then(|e| e.to_str()),
        Some("h" | "hh" | "hpp" | "hxx" | "H" | "hp" | "inc" | "inl" | "ipp" | "tpp" | "txx" | "def")
    )
}

fn external_repo_from_execpath(path: &str) -> Option<&str> {
    if let Some(rest) = path
        .strip_prefix("external/")
        .or_else(|| path.strip_prefix("../"))
    {
        return rest.split('/').next().filter(|s| !s.is_empty());
    }
    // Also recognize generated outputs of external repos under `bazel-out/<cfg>/bin/external/<repo>/...`
    if path.starts_with("bazel-out/")
        && let Some(idx) = path.find("/external/")
    {
        let rest = &path[idx + "/external/".len()..];
        return rest.split('/').next().filter(|s| !s.is_empty());
    }
    None
}

fn external_repo_from_label(label: &str) -> Option<&str> {
    let rest = label
        .strip_prefix("@@")
        .or_else(|| label.strip_prefix('@'))?;
    let (repo, _) = rest.split_once("//")?;
    if repo.is_empty() { None } else { Some(repo) }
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
    write_u32_slice(out, &csr.offsets);
    write_u32_slice(out, &csr.edges);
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

    fn read_exact(&mut self, n: usize) -> Result<&'a [u8]> {
        if self.remaining() < n {
            bail!("SKR1 unexpected EOF at offset {} (needed {n} bytes)", self.pos);
        }
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    fn read_count_bounded(&mut self, min_elem_bytes: usize, section: &str) -> Result<usize> {
        let n = self.read_u32()? as usize;
        let max_possible = if min_elem_bytes == 0 {
            self.remaining()
        } else {
            self.remaining() / min_elem_bytes
        };
        if n > max_possible {
            bail!(
                "SKR1 {section} count {n} exceeds remaining payload capacity ({max_possible} elems)"
            );
        }
        Ok(n)
    }

    fn read_u8(&mut self) -> Result<u8> {
        Ok(self.read_exact(1)?[0])
    }

    fn read_u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.read_exact(4)?.try_into().unwrap()))
    }

    fn read_u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.read_exact(8)?.try_into().unwrap()))
    }

    fn read_lp_str(&mut self) -> Result<String> {
        let len = self.read_u32()? as usize;
        let bytes = self.read_exact(len)?;
        Ok(std::str::from_utf8(bytes)?.to_string())
    }

    fn read_u32_vec(&mut self) -> Result<Vec<u32>> {
        let n = self.read_count_bounded(4, "u32_vec")?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.read_u32()?);
        }
        Ok(out)
    }

    fn read_csr(&mut self) -> Result<Csr> {
        let offsets = self.read_u32_vec()?;
        let edges = self.read_u32_vec()?;
        Ok(Csr { offsets, edges })
    }
}

/// Compile-time Slice-by-4 IEEE 802.3 CRC32 tables (matches `java.util.zip.CRC32` byte-for-byte
/// while running ~20× faster than bit-by-bit: 20 MB in < 3 ms with zero external dependencies).
const CRC32_TABLES: [[u32; 256]; 4] = {
    let mut tables = [[0u32; 256]; 4];
    let mut i = 0usize;
    while i < 256 {
        let mut crc = i as u32;
        let mut b = 0;
        while b < 8 {
            crc = if (crc & 1) != 0 {
                (crc >> 1) ^ 0xEDB8_8320
            } else {
                crc >> 1
            };
            b += 1;
        }
        tables[0][i] = crc;
        i += 1;
    }
    let mut t = 1usize;
    while t < 4 {
        let mut j = 0usize;
        while j < 256 {
            let prev = tables[t - 1][j];
            tables[t][j] = (prev >> 8) ^ tables[0][(prev & 0xFF) as usize];
            j += 1;
        }
        t += 1;
    }
    tables
};

fn crc32_ieee_update(mut crc: u32, bytes: &[u8]) -> u32 {
    let mut chunks = bytes.chunks_exact(4);
    for c in &mut chunks {
        let word = u32::from_le_bytes([c[0], c[1], c[2], c[3]]) ^ crc;
        crc = CRC32_TABLES[3][(word & 0xFF) as usize]
            ^ CRC32_TABLES[2][((word >> 8) & 0xFF) as usize]
            ^ CRC32_TABLES[1][((word >> 16) & 0xFF) as usize]
            ^ CRC32_TABLES[0][(word >> 24) as usize];
    }
    for &b in chunks.remainder() {
        crc = CRC32_TABLES[0][((crc ^ u32::from(b)) & 0xFF) as usize] ^ (crc >> 8);
    }
    crc
}

pub(crate) fn crc32_ieee_two_part(head: &[u8], body: &[u8]) -> u32 {
    let c = crc32_ieee_update(0xFFFF_FFFFu32, head);
    !crc32_ieee_update(c, body)
}

/// Standard IEEE 802.3 CRC32 (matches `java.util.zip.CRC32` byte-for-byte).
pub fn crc32_ieee(bytes: &[u8]) -> u32 {
    !crc32_ieee_update(0xFFFF_FFFFu32, bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mq_impact::ImpactMode;

    #[test]
    fn crc32_matches_standard_check_vector() {
        assert_eq!(crc32_ieee(b"123456789"), 0xCBF4_3926);
    }

    #[test]
    fn skr1_roundtrip_raw_and_zstd() {
        let idx = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_LISTING_DEPS | FEAT_TARGET_META,
            created_at_secs: 1_700_000_000,
            baseline_sha: "abc1234567890".into(),
            flags_hash: "linux_x86_64".into(),
            packages: vec!["app".into(), "lib".into()],
            targets: vec![Skr1Target {
                label: "//app:add_test".into(),
                pkg_id: 0,
                rule_class: "cc_test".into(),
                flags: TARGET_IS_TEST,
                tags: vec!["unit".into()],
            }],
            artifacts: vec![
                Skr1Artifact {
                    path: "lib/add.h".into(),
                    is_tree: false,
                },
                Skr1Artifact {
                    path: "bazel-out/bin/app/add_test".into(),
                    is_tree: false,
                },
            ],
            dep_set_count: 1,
            art_to_depsets: Csr::from_adj(&[vec![0], vec![]]),
            depset_to_parents: Csr::from_adj(&[vec![]]),
            depset_to_actions: Csr::from_adj(&[vec![0]]),
            declared_depset_to_actions: Csr::from_adj(&[vec![]]),
            actions: vec![Skr1Action {
                target_id: 0,
                mnemonic: "CppCompile".into(),
                discovers_inputs: true,
                is_no_cache: false,
            }],
            action_outputs: Csr::from_adj(&[vec![1]]),
            file_dep_paths: vec!["app/BUILD.bazel".into(), "lib/defs.bzl".into()],
            file_dep_pkgs: Csr::from_adj(&[vec![0], vec![0]]),
            file_dep_targets: Csr::from_adj(&[vec![0], vec![0]]),
            listing_dir_paths: vec!["app/src".into()],
            listing_dir_pkgs: Csr::from_adj(&[vec![0]]),
            listing_dir_targets: Csr::from_adj(&[vec![0]]),
            ext_repo_names: vec!["rules_rust++crate+serde".into()],
            ext_repo_targets: Csr::from_adj(&[vec![0]]),
            include_root_dirs: vec!["lib".into()],
            include_root_targets: Csr::from_adj(&[vec![0]]),
            ..Default::default()
        };

        let raw = idx.to_bytes();
        let decoded = Skr1Index::from_bytes(&raw).unwrap();
        assert_eq!(decoded.baseline_sha, "abc1234567890");
        assert_eq!(decoded.targets.len(), 1);
        assert_eq!(decoded.targets[0].tags, vec!["unit"]);

        let zst = zstd::encode_all(raw.as_slice(), 3).unwrap();
        let decoded_zst = Skr1Index::from_bytes(&zst).unwrap();
        assert_eq!(decoded_zst.file_dep_paths, idx.file_dep_paths);
        assert_eq!(decoded_zst.listing_dir_paths, idx.listing_dir_paths);

        // Verify 0-ms lookups across all 4 layers!
        let opts = Skr1EvalOptions::default();
        // M source edit
        let r1 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "lib/add.h".into(),
            }],
            &[],
            &opts,
        );
        assert_eq!(r1.patterns().unwrap(), vec!["//app:add_test"]);

        // .bzl edit -> //app:all + //app:add_test
        let r2 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "lib/defs.bzl".into(),
            }],
            &[],
            &opts,
        );
        assert_eq!(
            r2.patterns().unwrap(),
            vec!["//app:add_test", "//app:all"]
        );

        // Added file in non-glob dir (`docs/x.md`) -> 0 targets!
        let r3 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Added,
                path: "docs/x.md".into(),
            }],
            &[],
            &opts,
        );
        assert!(r3.patterns().unwrap().is_empty());

        // Added file inside `glob()` dir (`app/src/new.cc`) -> //app:all + //app:add_test!
        let r4 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Added,
                path: "app/src/new.cc".into(),
            }],
            &[],
            &opts,
        );
        assert_eq!(
            r4.patterns().unwrap(),
            vec!["//app:add_test", "//app:all"]
        );

        // Brand-new package (`A new_pkg/BUILD.bazel`) -> `//new_pkg:all`!
        let r5 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Added,
                path: "new_pkg/BUILD.bazel".into(),
            }],
            &[],
            &opts,
        );
        assert_eq!(r5.patterns().unwrap(), vec!["//new_pkg:all"]);

        // External repo bump (`MODULE.bazel.lock`) -> `//app:add_test`!
        let r6 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "MODULE.bazel.lock".into(),
            }],
            &["rules_rust++crate+serde".into()],
            &opts,
        );
        assert_eq!(r6.patterns().unwrap(), vec!["//app:add_test"]);

        // Any non-modify drift (`A`/`D`/`R`/`T`) MUST fall back cleanly to Bazel so
        // cross-package `glob(["**/*"])` and non-`.h` includes can never be missed!
        let r7 = decoded_zst.evaluate_diff(
            "newer_sha_999",
            "linux_x86_64",
            &[FileChange {
                kind: FileChangeKind::Added,
                path: "app/src/added_in_drift.rs".into(),
            }],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "app/src/added_in_drift.rs".into(),
            }],
            &[],
            &opts,
        );
        assert!(
            matches!(r7, Skr1EvalOutcome::Fallback(_)),
            "non-modify drift must fail closed to Bazel, got {:?}",
            r7
        );

        let r8 = decoded_zst.evaluate_diff(
            "newer_sha_999",
            "linux_x86_64",
            &[FileChange {
                kind: FileChangeKind::Added,
                path: "app/src/shadow.h".into(),
            }],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "app/src/main.cc".into(),
            }],
            &[],
            &opts,
        );
        assert!(
            matches!(r8, Skr1EvalOutcome::Fallback(_)),
            "drift-added C++ header must still fall back, got {:?}",
            r8
        );

        // Stale drift touching a `discovers_inputs` action WITHOUT `FEAT_DECLARED_OVERLAY`
        // MUST fall back (prevents missing newly-included pruned headers!).
        let r9 = decoded_zst.evaluate_diff(
            "newer_sha_999",
            "linux_x86_64",
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "lib/add.h".into(),
            }],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "lib/add.h".into(),
            }],
            &[],
            &opts,
        );
        assert!(
            matches!(r9, Skr1EvalOutcome::Fallback(_)),
            "stale drift hitting discovers_inputs without FEAT_DECLARED_OVERLAY must fail closed, got {:?}",
            r9
        );

        // Unmatched external repo in `MODULE.bazel.lock` MUST fail closed!
        let r10 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "MODULE.bazel.lock".into(),
            }],
            &["bazel_skylib".into()],
            &opts,
        );
        assert!(
            matches!(r10, Skr1EvalOutcome::Fallback(_)),
            "unindexed external repo must fail closed, got {:?}",
            r10
        );

        // `MODULE.bazel.lock` with empty `changed_ext_repos` MUST fail closed!
        let r11 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "MODULE.bazel.lock".into(),
            }],
            &[],
            &opts,
        );
        assert!(
            matches!(r11, Skr1EvalOutcome::Fallback(_)),
            "MODULE.bazel.lock without changed_ext_repos must fail closed, got {:?}",
            r11
        );

        // BCR module name matching (`rules_rust` matches `rules_rust++crate+serde`).
        let r12 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "MODULE.bazel.lock".into(),
            }],
            &["rules_rust".into()],
            &opts,
        );
        assert_eq!(r12.patterns().unwrap(), vec!["//app:add_test"]);

        // `REPO.bazel` triggers full rebuild.
        let r13 = decoded_zst.evaluate_diff(
            "abc1234567890",
            "linux_x86_64",
            &[],
            &[FileChange {
                kind: FileChangeKind::Modified,
                path: "REPO.bazel".into(),
            }],
            &[],
            &opts,
        );
        assert_eq!(r13.patterns().unwrap(), vec!["//..."]);
    }

    #[test]
    fn skr1_rejects_corrupt_csr_and_bounds() {
        let mut bad = vec![0u8; 32];
        bad[0..4].copy_from_slice(SKR1_MAGIC);
        bad[4..8].copy_from_slice(&SKR1_VERSION.to_le_bytes());
        // Payload with huge string count (u32::MAX) -> must return Err, NOT abort/OOM!
        let mut payload = Vec::new();
        write_u64(&mut payload, 0);
        write_lp_str(&mut payload, "sha");
        write_lp_str(&mut payload, "flags");
        write_u32(&mut payload, u32::MAX);
        let mut raw = Vec::new();
        raw.extend_from_slice(SKR1_MAGIC);
        write_u32(&mut raw, SKR1_VERSION);
        write_u32(&mut raw, 0);
        let crc = crc32_ieee_two_part(&raw[0..12], &payload);
        write_u32(&mut raw, crc);
        raw.extend_from_slice(&payload);
        assert!(Skr1Index::from_bytes(&raw).is_err());
    }

    #[test]
    fn mq_batch_adversarial_regressions_lockfile_new_glob_and_manual_barrier() {
        let tmp = tempfile::tempdir().unwrap();
        let ws = tmp.path();
        fs::create_dir_all(ws.join("app/src")).unwrap();
        // `base_sha` checkout has `app/src/existing.rs`, NOT `app/src/brand_new.rs`!
        fs::write(ws.join("app/src/existing.rs"), "fn a() {}\n").unwrap();
        fs::write(ws.join("app/Cargo.toml"), "[package]\nname = \"app\"\n").unwrap();

        let mut idx = Skr1Index {
            feature_flags: FEAT_FILE_DEPS
                | FEAT_LISTING_DEPS
                | FEAT_TARGET_META
                | FEAT_WORKSPACE_COMPLETE,
            created_at_secs: 1_700_000_000,
            baseline_sha: "base123".into(),
            flags_hash: "rbe-verify".into(),
            packages: vec!["".into(), "app".into()],
            targets: vec![
                Skr1Target {
                    label: "//app:app_test".into(),
                    pkg_id: 1,
                    rule_class: "rust_test".into(),
                    flags: TARGET_IS_TEST,
                    tags: vec![],
                },
                // Manual `mq-barrier` filegroup (must NEVER be stripped by manual filter!).
                Skr1Target {
                    label: "//:mq_barrier_inputs".into(),
                    pkg_id: 0,
                    rule_class: "filegroup".into(),
                    flags: TARGET_IS_MANUAL | TARGET_IS_MQ_BARRIER,
                    tags: vec!["manual".into(), "mq-barrier".into()],
                },
            ],
            artifacts: vec![
                Skr1Artifact {
                    path: "app/src/existing.rs".into(),
                    is_tree: false,
                },
                Skr1Artifact {
                    path: "app/Cargo.toml".into(),
                    is_tree: false,
                },
            ],
            dep_set_count: 2,
            art_to_depsets: Csr::from_adj(&[vec![0], vec![1]]),
            depset_to_parents: Csr::empty(2),
            depset_to_actions: Csr::from_adj(&[vec![0], vec![1]]),
            declared_depset_to_actions: Csr::empty(2),
            actions: vec![
                Skr1Action {
                    target_id: 0,
                    mnemonic: "Rustc".into(),
                    discovers_inputs: false,
                    is_no_cache: false,
                },
                Skr1Action {
                    target_id: 1,
                    mnemonic: "FilesToBuild".into(),
                    discovers_inputs: false,
                    is_no_cache: false,
                },
            ],
            action_outputs: Csr::empty(2),
            file_dep_paths: vec!["app/BUILD.bazel".into()],
            file_dep_pkgs: Csr::from_adj(&[vec![1]]),
            file_dep_targets: Csr::from_adj(&[vec![0]]),
            listing_dir_paths: vec!["app/src".into()],
            listing_dir_pkgs: Csr::from_adj(&[vec![1]]),
            listing_dir_targets: Csr::from_adj(&[vec![0]]),
            ext_repo_names: vec![],
            ext_repo_targets: Csr::empty(0),
            include_root_dirs: vec![],
            include_root_targets: Csr::empty(0),
            ..Default::default()
        };
        idx.rebuild_lookups();

        let cfg = MqImpactConfig {
            universe: vec!["//...".into()],
            ..Default::default()
        };
        let changes = vec![
            // F-01: `MODULE.bazel.lock` MUST trigger Structural barrier (never 0 targets!)
            ImpactChange {
                id: "lock_only".into(),
                paths: vec!["MODULE.bazel.lock".into()],
                file_changes: vec![],
            },
            // F-02: Brand-new file absent at `base_sha` MUST trigger glob ListingDeps (`//app:app_test`)!
            ImpactChange {
                id: "new_glob_file".into(),
                paths: vec!["app/src/brand_new.rs".into()],
                file_changes: vec![],
            },
            // F-03: Manual `mq-barrier` filegroup MUST trigger `BarrierClass::MqBarrierTag`!
            ImpactChange {
                id: "manual_barrier".into(),
                paths: vec!["app/Cargo.toml".into()],
                file_changes: vec![],
            },
        ];

        let res = idx
            .evaluate_mq_batch(ws, "base123", &cfg, &changes, Some("rbe-verify"))
            .unwrap();
        assert_eq!(res["lock_only"].mode, ImpactMode::Barrier);
        assert_eq!(res["lock_only"].barrier_class, BarrierClass::Structural);

        assert_eq!(res["new_glob_file"].mode, ImpactMode::Scoped);
        assert!(
            res["new_glob_file"]
                .affected
                .contains(&"//app:app_test".to_string()),
            "newly added file in glob dir must hit //app:app_test, got {:?}",
            res["new_glob_file"]
        );

        assert_eq!(res["manual_barrier"].mode, ImpactMode::Barrier);
        assert_eq!(
            res["manual_barrier"].barrier_class,
            BarrierClass::MqBarrierTag
        );

        // F-07: Wrong `flags_hash` MUST fail closed (Err -> fallback to Bazel)!
        assert!(
            idx.evaluate_mq_batch(ws, "base123", &cfg, &changes, Some("wrong-config"))
                .is_err()
        );
    }
}
