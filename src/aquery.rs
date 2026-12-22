//! Streaming Bazel `aquery` (`AnalysisProtosV2`) decoder and inverted action-cache index.
//!
//! Instead of naively flattening `DepSetOfFiles` per action (which blows up O(actions * toolchain_files)),
//! this module inverts the `Artifact -> DepSetOfFiles -> Action -> OutputArtifact` DAG directly in
//! linear `O(V + E)` time and memory, preserving:
//! - Exact post-discovery pruned inputs (`bazel aquery --noinclude_pruned_inputs --noinclude_commandline`)
//! - Gap-free non-spawn actions (`TemplateExpansion`, `FileWrite`, `Symlink`, `no-cache`, `TestRunner`)
//! - `TreeArtifact` directory prefix stitching
//! - TLA+-verified Stale-Drift Widening (`spec/InvertedActionCache.tla`)
//! - Scoped incremental patching (for `git-mq` landed batches)

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{self, BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};

use anyhow::{Context, Result, bail};
use prost::Message;
use rustc_hash::{FxHashMap, FxHashSet};

// ---------------------------------------------------------------------------
// Minimal `analysis_v2.proto` prost definitions (Bazel 7, 8, 9)
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Message)]
pub struct ActionGraphContainer {
    #[prost(message, repeated, tag = "1")]
    pub artifacts: Vec<AqueryArtifact>,
    #[prost(message, repeated, tag = "2")]
    pub actions: Vec<AqueryAction>,
    #[prost(message, repeated, tag = "3")]
    pub targets: Vec<AqueryTarget>,
    #[prost(message, repeated, tag = "4")]
    pub dep_set_of_files: Vec<DepSetOfFiles>,
    #[prost(message, repeated, tag = "5")]
    pub configuration: Vec<AqueryConfiguration>,
    #[prost(message, repeated, tag = "7")]
    pub rule_classes: Vec<RuleClass>,
    #[prost(message, repeated, tag = "8")]
    pub path_fragments: Vec<PathFragment>,
}

#[derive(Clone, PartialEq, Message)]
pub struct AqueryArtifact {
    #[prost(uint32, tag = "1")]
    pub id: u32,
    #[prost(uint32, tag = "2")]
    pub path_fragment_id: u32,
    #[prost(bool, tag = "3")]
    pub is_tree_artifact: bool,
}

#[derive(Clone, PartialEq, Message)]
pub struct AqueryAction {
    #[prost(uint32, tag = "1")]
    pub target_id: u32,
    #[prost(uint32, repeated, tag = "2")]
    pub aspect_descriptor_ids: Vec<u32>,
    #[prost(string, tag = "3")]
    pub action_key: String,
    #[prost(string, tag = "4")]
    pub mnemonic: String,
    #[prost(uint32, tag = "5")]
    pub configuration_id: u32,
    #[prost(uint32, repeated, tag = "8")]
    pub input_dep_set_ids: Vec<u32>,
    #[prost(uint32, repeated, tag = "9")]
    pub output_ids: Vec<u32>,
    #[prost(bool, tag = "10")]
    pub discovers_inputs: bool,
    #[prost(message, repeated, tag = "11")]
    pub execution_info: Vec<AqueryKeyValuePair>,
    #[prost(uint32, tag = "13")]
    pub primary_output_id: u32,
    #[prost(string, tag = "14")]
    pub execution_platform: String,
}

#[derive(Clone, PartialEq, Message)]
pub struct AqueryKeyValuePair {
    #[prost(string, tag = "1")]
    pub key: String,
    #[prost(string, tag = "2")]
    pub value: String,
}

#[derive(Clone, PartialEq, Message)]
pub struct AqueryTarget {
    #[prost(uint32, tag = "1")]
    pub id: u32,
    #[prost(string, tag = "2")]
    pub label: String,
    #[prost(uint32, tag = "3")]
    pub rule_class_id: u32,
}

#[derive(Clone, PartialEq, Message)]
pub struct RuleClass {
    #[prost(uint32, tag = "1")]
    pub id: u32,
    #[prost(string, tag = "2")]
    pub name: String,
}

#[derive(Clone, PartialEq, Message)]
pub struct DepSetOfFiles {
    #[prost(uint32, tag = "1")]
    pub id: u32,
    #[prost(uint32, repeated, tag = "2")]
    pub transitive_dep_set_ids: Vec<u32>,
    #[prost(uint32, repeated, tag = "3")]
    pub direct_artifact_ids: Vec<u32>,
}

#[derive(Clone, PartialEq, Message)]
pub struct AqueryConfiguration {
    #[prost(uint32, tag = "1")]
    pub id: u32,
    #[prost(string, tag = "2")]
    pub mnemonic: String,
    #[prost(string, tag = "3")]
    pub platform_name: String,
    #[prost(string, tag = "4")]
    pub checksum: String,
    #[prost(bool, tag = "5")]
    pub is_tool: bool,
}

#[derive(Clone, PartialEq, Message)]
pub struct PathFragment {
    #[prost(uint32, tag = "1")]
    pub id: u32,
    #[prost(string, tag = "2")]
    pub label: String,
    #[prost(uint32, tag = "3")]
    pub parent_id: u32,
}

// ---------------------------------------------------------------------------
// Varint length-delimited `streamed_proto` reader for `ActionGraphContainer`
// ---------------------------------------------------------------------------

/// Maximum single protobuf frame accepted from `bazel aquery --output=streamed_proto` (256 MiB).
const MAX_AQUERY_MESSAGE_BYTES: usize = 256 * 1024 * 1024;
/// Maximum stderr bytes captured from `bazel aquery` while draining concurrently (256 KiB).
const MAX_AQUERY_STDERR_BYTES: usize = 256 * 1024;

pub struct StreamedAqueryReader<R: BufRead> {
    reader: R,
    buf: Vec<u8>,
}

impl<R: BufRead> StreamedAqueryReader<R> {
    pub fn new(reader: R) -> Self {
        Self {
            reader,
            buf: Vec::with_capacity(4096),
        }
    }

    pub fn next_container(&mut self) -> io::Result<Option<ActionGraphContainer>> {
        let raw_len = match read_varint(&mut self.reader)? {
            Some(l) => l,
            None => return Ok(None),
        };
        let len = usize::try_from(raw_len).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("aquery frame length {raw_len} overflows usize"),
            )
        })?;
        if len > MAX_AQUERY_MESSAGE_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "aquery frame length {len} exceeds maximum {MAX_AQUERY_MESSAGE_BYTES} bytes"
                ),
            ));
        }
        self.buf.resize(len, 0);
        self.reader.read_exact(&mut self.buf)?;
        ActionGraphContainer::decode(self.buf.as_slice())
            .map(Some)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    }
}

fn read_varint<R: BufRead>(reader: &mut R) -> io::Result<Option<u64>> {
    let mut result: u64 = 0;
    let mut shift = 0u32;
    let mut first = true;
    loop {
        let mut byte = [0u8; 1];
        match reader.read(&mut byte)? {
            0 => {
                if first {
                    return Ok(None);
                }
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "truncated varint in aquery streamed_proto",
                ));
            }
            _ => {
                first = false;
                let b = byte[0];
                if shift == 63 && b > 1 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "varint overflow in aquery streamed_proto",
                    ));
                }
                result |= ((b & 0x7f) as u64) << shift;
                if b & 0x80 == 0 {
                    return Ok(Some(result));
                }
                shift += 7;
                if shift >= 64 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "varint overflow in aquery streamed_proto",
                    ));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Decoded ActionGraph + Linear-Time Inverted Action-Cache Index
// ---------------------------------------------------------------------------

/// High-level diagnostics collected while decoding an `aquery` stream.
#[derive(Debug, Clone, Default)]
pub struct AqueryStats {
    pub frames: usize,
    pub path_fragments: usize,
    pub artifacts: usize,
    pub tree_artifacts: usize,
    pub dep_sets: usize,
    pub dep_set_direct_edges: usize,
    pub dep_set_transitive_edges: usize,
    pub targets: usize,
    pub actions: usize,
    pub discovers_inputs_actions: usize,
    pub no_cache_actions: usize,
    pub non_spawn_actions: usize,
    pub aspect_actions: usize,
    pub mnemonic_counts: BTreeMap<String, usize>,
}

/// Compact representation of a single decoded action in the inverted index.
#[derive(Debug, Clone)]
pub struct IndexedAction {
    pub target_label: String,
    pub mnemonic: String,
    pub action_key: String,
    pub discovers_inputs: bool,
    pub is_no_cache: bool,
    pub primary_output_path: String,
    pub input_dep_set_ids: Vec<u32>,
    /// Optional widened declared input dep_sets (for `discovers_inputs` actions
    /// when Stale-Drift Widening un-prunes a dirty action).
    pub declared_extra_dep_set_ids: Vec<u32>,
    pub output_artifact_ids: Vec<u32>,
}

/// Inverted Action-Cache Index built directly from Bazel's `aquery --output=streamed_proto`.
///
/// Reverses the `Artifact -> DepSetOfFiles -> Action -> OutputArtifact -> Target` DAG in
/// linear `O(V + E)` time without flattening `DepSetOfFiles`.
#[derive(Debug, Clone, Default)]
pub struct InvertedActionIndex {
    pub index_sha: String,
    pub flags_fingerprint: String,
    pub stats: AqueryStats,

    /// Artifact execpath by Bazel artifact ID.
    pub artifact_paths: FxHashMap<u32, String>,
    /// Execpath -> list of artifact IDs (usually 1, >1 if multi-config or aspect shares execpath).
    pub path_to_artifacts: FxHashMap<String, Vec<u32>>,
    /// TreeArtifact execpath prefixes (e.g. `bazel-out/.../gen_dir`) -> artifact ID.
    pub tree_artifact_prefixes: Vec<(String, u32)>,

    /// Reverse edges inside the `DepSetOfFiles` DAG:
    /// `artifact_id -> dep_set_ids` directly containing it.
    pub artifact_to_depsets: FxHashMap<u32, Vec<u32>>,
    /// `child_dep_set_id -> parent_dep_set_ids` transitively referencing it.
    pub depset_to_parents: FxHashMap<u32, Vec<u32>>,
    /// `dep_set_id -> action indices` referencing it as a pruned/active input.
    pub depset_to_actions: FxHashMap<u32, Vec<usize>>,
    /// `dep_set_id -> action indices` referencing it ONLY when widened (declared \ pruned).
    pub declared_depset_to_actions: FxHashMap<u32, Vec<usize>>,

    /// Flat list of actions.
    pub actions: Vec<IndexedAction>,
    /// True when `aquery --include_pruned_inputs` populated `depset_to_actions` with full
    /// declared + scheduling inputs directly (guarantees `FEAT_DECLARED_OVERLAY` in one pass).
    pub includes_declared_inputs: bool,
    /// Known Bazel workspace package directories (e.g. `""`, `"lib"`, `"crates/foo"`).
    pub known_packages: BTreeSet<String>,
    /// Known Bazel source file execpaths seen as inputs (not under `bazel-out/` or `external/`).
    pub known_source_files: FxHashSet<String>,
}

/// Git diff entry status (`git diff --name-status`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FileChangeKind {
    Modified,
    Added,
    Deleted,
    Renamed,
    TypeChanged,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileChange {
    pub kind: FileChangeKind,
    pub path: String,
}

/// Reason why the PR fast path fell back to a Bazel query/cquery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FallbackReason {
    FlagsMismatch,
    UnauthenticatedRevision,
    MissingDeclaredOverlay,
    StructuralFileInDrift(String),
    NonModifyInDrift(FileChangeKind, String),
    StaleIndexWithoutWidening,
    StructuralFileInPr(String),
    NonModifyInPr(FileChangeKind, String),
    UnknownSourceFileMiss(String),
}

/// Result of evaluating a PR diff against `InvertedActionIndex`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FastPathResult {
    /// Resolved in-memory with 0 Bazel invocations.
    FastPath {
        targets: BTreeSet<String>,
        widened_actions: usize,
    },
    /// Must fall back to `bazel-delta` query/cquery + `BDLT`.
    Fallback(FallbackReason),
}

/// Guard configuration for `evaluate_pr` (mirrors `spec/InvertedActionCache.tla`).
#[derive(Debug, Clone)]
pub struct FastPathPolicy {
    pub allow_stale_drift_widening: bool,
    pub allow_non_package_add_delete: bool,
    pub fallback_on_zero_hit_known_source: bool,
    pub extra_structural_paths: FxHashSet<String>,
}

impl Default for FastPathPolicy {
    fn default() -> Self {
        Self {
            allow_stale_drift_widening: true,
            allow_non_package_add_delete: false,
            fallback_on_zero_hit_known_source: false,
            extra_structural_paths: FxHashSet::default(),
        }
    }
}

impl InvertedActionIndex {
    /// Streams an `aquery --output=streamed_proto` reader directly into an `InvertedActionIndex`.
    pub fn from_streamed_proto<R: BufRead>(
        reader: R,
        index_sha: impl Into<String>,
        flags_fingerprint: impl Into<String>,
    ) -> io::Result<Self> {
        let mut aquery = StreamedAqueryReader::new(reader);

        let mut fragments: FxHashMap<u32, (String, u32)> = FxHashMap::default();
        let mut raw_artifacts: Vec<AqueryArtifact> = Vec::new();
        let mut raw_actions: Vec<AqueryAction> = Vec::new();
        let mut raw_targets: FxHashMap<u32, String> = FxHashMap::default();
        let mut raw_depsets: Vec<DepSetOfFiles> = Vec::new();
        let mut stats = AqueryStats::default();

        while let Some(c) = aquery.next_container()? {
            stats.frames += 1;
            for pf in c.path_fragments {
                fragments.insert(pf.id, (pf.label, pf.parent_id));
            }
            for a in c.artifacts {
                if a.is_tree_artifact {
                    stats.tree_artifacts += 1;
                }
                raw_artifacts.push(a);
            }
            for t in c.targets {
                raw_targets.insert(t.id, crate::label::normalize_label(&t.label).into_owned());
            }
            for ds in c.dep_set_of_files {
                stats.dep_set_direct_edges += ds.direct_artifact_ids.len();
                stats.dep_set_transitive_edges += ds.transitive_dep_set_ids.len();
                raw_depsets.push(ds);
            }
            for act in c.actions {
                raw_actions.push(act);
            }
        }

        stats.path_fragments = fragments.len();
        stats.artifacts = raw_artifacts.len();
        stats.dep_sets = raw_depsets.len();
        stats.targets = raw_targets.len();
        stats.actions = raw_actions.len();

        // Memoized O(N) reconstruction of path fragments.
        let mut resolved_frags: FxHashMap<u32, String> =
            FxHashMap::with_capacity_and_hasher(fragments.len(), Default::default());
        let frag_ids: Vec<u32> = fragments.keys().copied().collect();
        for id in frag_ids {
            resolve_fragment(id, &fragments, &mut resolved_frags);
        }

        let mut idx = Self {
            index_sha: index_sha.into(),
            flags_fingerprint: flags_fingerprint.into(),
            stats,
            ..Default::default()
        };

        // Populate known packages from target labels (`//pkg:name` -> `"pkg"`).
        for label in raw_targets.values() {
            if let Some(pkg) = package_from_label(label) {
                idx.known_packages.insert(pkg.to_string());
            }
        }

        // Index artifacts.
        idx.artifact_paths.reserve(raw_artifacts.len());
        idx.path_to_artifacts.reserve(raw_artifacts.len());
        for a in raw_artifacts {
            let path = resolved_frags
                .get(&a.path_fragment_id)
                .cloned()
                .unwrap_or_default();
            if a.is_tree_artifact && !path.is_empty() {
                idx.tree_artifact_prefixes.push((path.clone(), a.id));
            }
            if is_workspace_source_execpath(&path) {
                idx.known_source_files.insert(path.clone());
            }
            idx.path_to_artifacts
                .entry(path.clone())
                .or_default()
                .push(a.id);
            idx.artifact_paths.insert(a.id, path);
        }

        // Invert DepSetOfFiles DAG in O(edges).
        for ds in raw_depsets {
            for art_id in ds.direct_artifact_ids {
                idx.artifact_to_depsets.entry(art_id).or_default().push(ds.id);
            }
            for child_ds in ds.transitive_dep_set_ids {
                idx.depset_to_parents.entry(child_ds).or_default().push(ds.id);
            }
        }

        // Index actions + reverse dep_set -> action edges.
        idx.actions.reserve(raw_actions.len());
        for act in raw_actions {
            if act.discovers_inputs {
                idx.stats.discovers_inputs_actions += 1;
            }
            if !act.aspect_descriptor_ids.is_empty() {
                idx.stats.aspect_actions += 1;
            }
            let is_no_cache = act
                .execution_info
                .iter()
                .any(|kv| kv.key == "no-cache" || kv.key == "no-remote-cache");
            if is_no_cache {
                idx.stats.no_cache_actions += 1;
            }
            if is_non_spawn_mnemonic(&act.mnemonic) {
                idx.stats.non_spawn_actions += 1;
            }
            *idx.stats
                .mnemonic_counts
                .entry(act.mnemonic.clone())
                .or_insert(0) += 1;

            let target_label = raw_targets
                .get(&act.target_id)
                .cloned()
                .unwrap_or_default();
            let primary_output_path = idx
                .artifact_paths
                .get(&act.primary_output_id)
                .cloned()
                .unwrap_or_default();

            let action_idx = idx.actions.len();
            for &ds_id in &act.input_dep_set_ids {
                idx.depset_to_actions
                    .entry(ds_id)
                    .or_default()
                    .push(action_idx);
            }

            idx.actions.push(IndexedAction {
                target_label,
                mnemonic: act.mnemonic,
                action_key: act.action_key,
                discovers_inputs: act.discovers_inputs,
                is_no_cache,
                primary_output_path,
                input_dep_set_ids: act.input_dep_set_ids,
                declared_extra_dep_set_ids: Vec::new(),
                output_artifact_ids: act.output_ids,
            });
        }

        Ok(idx)
    }

    /// Overlays the declared (un-pruned) `aquery --include_pruned_inputs` graph onto this
    /// pruned index so Stale-Drift Widening can widen dirty `discovers_inputs` actions
    /// back to their exact Bazel sandbox `DeclaredInputs(a)` without calling Bazel.
    pub fn attach_declared_overlay(&mut self, declared: &InvertedActionIndex) {
        // Map primary (or first output) path -> all matching action indices so multiple
        // discovering actions sharing an output path never overwrite each other.
        let mut by_primary_output: FxHashMap<String, Vec<usize>> =
            FxHashMap::with_capacity_and_hasher(self.actions.len(), Default::default());
        for (i, a) in self.actions.iter().enumerate() {
            if !a.discovers_inputs {
                continue;
            }
            let key = if !a.primary_output_path.is_empty() {
                a.primary_output_path.clone()
            } else if let Some(first_out) = a
                .output_artifact_ids
                .first()
                .and_then(|id| self.artifact_paths.get(id))
                .filter(|p| !p.is_empty())
            {
                first_out.clone()
            } else {
                continue;
            };
            by_primary_output.entry(key).or_default().push(i);
        }

        // Build forward depset adjacency ONCE for `declared` instead of rebuilding per action!
        let (ds_children, ds_arts) = declared.build_forward_depset_maps();
        let declared_trees: FxHashSet<&str> = declared
            .tree_artifact_prefixes
            .iter()
            .map(|(p, _)| p.as_str())
            .collect();
        let mut existing_trees: FxHashSet<(String, u32)> =
            self.tree_artifact_prefixes.iter().cloned().collect();

        // Collect all artifacts declared for each discovering action in `declared`,
        // and wire synthetic dep_set IDs (high bit set) into `declared_depset_to_actions`.
        let mut next_synth_ds = 0x8000_0000u32;
        for d_act in &declared.actions {
            if !d_act.discovers_inputs {
                continue;
            }
            let key = if !d_act.primary_output_path.is_empty() {
                d_act.primary_output_path.as_str()
            } else if let Some(first_out) = d_act
                .output_artifact_ids
                .first()
                .and_then(|id| declared.artifact_paths.get(id))
                .filter(|p| !p.is_empty())
            {
                first_out.as_str()
            } else {
                continue;
            };
            let Some(self_indices) = by_primary_output.get(key) else {
                continue;
            };
            let declared_paths =
                declared.expand_action_input_paths_with_maps(d_act, &ds_children, &ds_arts);
            let ds_id = next_synth_ds;
            next_synth_ds += 1;

            let mut attached_any = false;
            for p in declared_paths {
                let art_ids = self.ensure_artifact_ids_for_path(&p);
                for art_id in art_ids {
                    if declared_trees.contains(p.as_str())
                        && existing_trees.insert((p.clone(), art_id))
                    {
                        self.tree_artifact_prefixes.push((p.clone(), art_id));
                    }
                    self.artifact_to_depsets
                        .entry(art_id)
                        .or_default()
                        .push(ds_id);
                    attached_any = true;
                }
            }
            if attached_any {
                for &self_idx in self_indices {
                    self.actions[self_idx].declared_extra_dep_set_ids.push(ds_id);
                    self.declared_depset_to_actions
                        .entry(ds_id)
                        .or_default()
                        .push(self_idx);
                }
            }
        }
    }

    /// Incrementally patches actions belonging to targets in `scoped` (e.g., from a landed
    /// `git-mq` batch running `aquery --noinclude_pruned_inputs <batch_targets>`) and
    /// advances `index_sha`.
    pub fn patch_from_scoped(&mut self, scoped: &InvertedActionIndex, new_sha: impl Into<String>) {
        // A06/R2-#6: Conservatively downgrade complete single-pass declared coverage if
        // patching from a pruned scoped index.
        self.includes_declared_inputs &= scoped.includes_declared_inputs;
        let updated_targets: FxHashSet<&str> = scoped
            .actions
            .iter()
            .map(|a| a.target_label.as_str())
            .collect();

        // Mark old actions for updated targets as tombstoned by clearing their target_label
        // and outputs (keeps existing action indices valid in O(1)).
        for a in &mut self.actions {
            if updated_targets.contains(a.target_label.as_str()) {
                a.target_label.clear();
                a.output_artifact_ids.clear();
                a.input_dep_set_ids.clear();
                a.declared_extra_dep_set_ids.clear();
            }
        }

        // Assign fresh synthetic dep_set IDs for the patched actions.
        let mut next_synth_ds = 0x4000_0000u32
            + (self.depset_to_actions.len() as u32)
            + (self.declared_depset_to_actions.len() as u32);

        // Preserve TreeArtifact prefixes introduced by patched actions.
        let scoped_trees: FxHashSet<&str> = scoped
            .tree_artifact_prefixes
            .iter()
            .map(|(p, _)| p.as_str())
            .collect();
        let mut existing_trees: FxHashSet<(String, u32)> =
            self.tree_artifact_prefixes.iter().cloned().collect();

        for s_act in &scoped.actions {
            let input_paths = scoped.expand_action_input_paths(s_act);
            let output_paths: Vec<String> = s_act
                .output_artifact_ids
                .iter()
                .filter_map(|id| scoped.artifact_paths.get(id).cloned())
                .collect();

            let ds_id = next_synth_ds;
            next_synth_ds += 1;

            for p in &input_paths {
                if is_workspace_source_execpath(p) {
                    self.known_source_files.insert(p.clone());
                }
                for art_id in self.ensure_artifact_ids_for_path(p) {
                    if scoped_trees.contains(p.as_str())
                        && existing_trees.insert((p.clone(), art_id))
                    {
                        self.tree_artifact_prefixes.push((p.clone(), art_id));
                    }
                    self.artifact_to_depsets
                        .entry(art_id)
                        .or_default()
                        .push(ds_id);
                }
            }

            let mut out_ids = Vec::with_capacity(output_paths.len());
            for p in &output_paths {
                for art_id in self.ensure_artifact_ids_for_path(p) {
                    if scoped_trees.contains(p.as_str())
                        && existing_trees.insert((p.clone(), art_id))
                    {
                        self.tree_artifact_prefixes.push((p.clone(), art_id));
                    }
                    out_ids.push(art_id);
                }
            }

            let action_idx = self.actions.len();
            self.depset_to_actions
                .entry(ds_id)
                .or_default()
                .push(action_idx);

            if let Some(pkg) = package_from_label(&s_act.target_label) {
                self.known_packages.insert(pkg.to_string());
            }

            self.actions.push(IndexedAction {
                target_label: s_act.target_label.clone(),
                mnemonic: s_act.mnemonic.clone(),
                action_key: s_act.action_key.clone(),
                discovers_inputs: s_act.discovers_inputs,
                is_no_cache: s_act.is_no_cache,
                primary_output_path: s_act.primary_output_path.clone(),
                input_dep_set_ids: vec![ds_id],
                declared_extra_dep_set_ids: Vec::new(),
                output_artifact_ids: out_ids,
            });
        }

        self.index_sha = new_sha.into();
    }

    fn ensure_artifact_ids_for_path(&mut self, path: &str) -> Vec<u32> {
        if let Some(existing) = self.path_to_artifacts.get(path) {
            return existing.clone();
        }
        let mut new_id = (self.artifact_paths.len() as u32).saturating_add(0x2000_0000);
        while self.artifact_paths.contains_key(&new_id) {
            new_id = new_id.wrapping_add(1);
        }
        self.artifact_paths.insert(new_id, path.to_string());
        self.path_to_artifacts.insert(path.to_string(), vec![new_id]);
        vec![new_id]
    }

    fn build_forward_depset_maps(
        &self,
    ) -> (FxHashMap<u32, Vec<u32>>, FxHashMap<u32, Vec<u32>>) {
        let mut ds_children: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for (&child, parents) in &self.depset_to_parents {
            for &parent in parents {
                ds_children.entry(parent).or_default().push(child);
            }
        }
        let mut ds_arts: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for (&art, dss) in &self.artifact_to_depsets {
            for &ds in dss {
                ds_arts.entry(ds).or_default().push(art);
            }
        }
        (ds_children, ds_arts)
    }

    fn expand_action_input_paths_with_maps(
        &self,
        action: &IndexedAction,
        ds_children: &FxHashMap<u32, Vec<u32>>,
        ds_arts: &FxHashMap<u32, Vec<u32>>,
    ) -> Vec<String> {
        let mut seen_ds = FxHashSet::default();
        let mut q = VecDeque::new();
        for &ds in &action.input_dep_set_ids {
            if seen_ds.insert(ds) {
                q.push_back(ds);
            }
        }
        let mut paths = BTreeSet::new();
        while let Some(ds) = q.pop_front() {
            if let Some(arts) = ds_arts.get(&ds) {
                for art in arts {
                    if let Some(p) = self.artifact_paths.get(art) {
                        paths.insert(p.clone());
                    }
                }
            }
            if let Some(children) = ds_children.get(&ds) {
                for &c in children {
                    if seen_ds.insert(c) {
                        q.push_back(c);
                    }
                }
            }
        }
        paths.into_iter().collect()
    }

    /// Expands all direct and transitive input execpaths for a single action (used for
    /// tests, diagnostics, overlays, and scoped patching).
    pub fn expand_action_input_paths(&self, action: &IndexedAction) -> Vec<String> {
        let (ds_children, ds_arts) = self.build_forward_depset_maps();
        self.expand_action_input_paths_with_maps(action, &ds_children, &ds_arts)
    }

    /// Reverse BFS from `seed_paths` through the inverted `(Artifact -> DepSet -> Action -> Output)`
    /// DAG. If `widened_actions` is non-empty, any action in `widened_actions` is ALSO triggered
    /// via its `declared_depset_to_actions` edges (Stale-Drift Widening).
    pub fn query_impacted(
        &self,
        seed_paths: &[&str],
        widened_actions: &FxHashSet<usize>,
    ) -> (FxHashSet<usize>, BTreeSet<String>) {
        let mut seen_artifacts: FxHashSet<u32> = FxHashSet::default();
        let mut seen_depsets: FxHashSet<u32> = FxHashSet::default();
        let mut seen_actions: FxHashSet<usize> = FxHashSet::default();
        let mut art_queue: VecDeque<u32> = VecDeque::new();
        let mut ds_queue: VecDeque<u32> = VecDeque::new();
        let mut impacted_targets: BTreeSet<String> = BTreeSet::new();

        for &raw in seed_paths {
            let norm = raw.trim_start_matches("./");
            if let Some(ids) = self.path_to_artifacts.get(norm) {
                for &id in ids {
                    if seen_artifacts.insert(id) {
                        art_queue.push_back(id);
                    }
                }
            }
            // TreeArtifact prefix matching: if a seed path falls inside a declared directory.
            for (prefix, tree_id) in &self.tree_artifact_prefixes {
                if norm == prefix
                    || (norm.starts_with(prefix.as_str())
                        && norm.as_bytes().get(prefix.len()) == Some(&b'/'))
                {
                    if seen_artifacts.insert(*tree_id) {
                        art_queue.push_back(*tree_id);
                    }
                }
            }
        }

        loop {
            while let Some(art_id) = art_queue.pop_front() {
                if let Some(dss) = self.artifact_to_depsets.get(&art_id) {
                    for &ds in dss {
                        if seen_depsets.insert(ds) {
                            ds_queue.push_back(ds);
                        }
                    }
                }
            }

            if ds_queue.is_empty() {
                break;
            }

            while let Some(ds) = ds_queue.pop_front() {
                if let Some(parents) = self.depset_to_parents.get(&ds) {
                    for &p in parents {
                        if seen_depsets.insert(p) {
                            ds_queue.push_back(p);
                        }
                    }
                }
                if let Some(acts) = self.depset_to_actions.get(&ds) {
                    for &act_idx in acts {
                        self.visit_action(
                            act_idx,
                            &mut seen_actions,
                            &mut seen_artifacts,
                            &mut art_queue,
                            &mut impacted_targets,
                        );
                    }
                }
                if !widened_actions.is_empty()
                    && let Some(acts) = self.declared_depset_to_actions.get(&ds)
                {
                    for &act_idx in acts {
                        if widened_actions.contains(&act_idx) {
                            self.visit_action(
                                act_idx,
                                &mut seen_actions,
                                &mut seen_artifacts,
                                &mut art_queue,
                                &mut impacted_targets,
                            );
                        }
                    }
                }
            }
        }

        (seen_actions, impacted_targets)
    }

    fn visit_action(
        &self,
        act_idx: usize,
        seen_actions: &mut FxHashSet<usize>,
        seen_artifacts: &mut FxHashSet<u32>,
        art_queue: &mut VecDeque<u32>,
        impacted_targets: &mut BTreeSet<String>,
    ) {
        if !seen_actions.insert(act_idx) {
            return;
        }
        let act = &self.actions[act_idx];
        if act.target_label.is_empty() {
            return; // tombstoned by scoped patch
        }
        impacted_targets.insert(act.target_label.clone());
        for &out_id in &act.output_artifact_ids {
            if seen_artifacts.insert(out_id) {
                art_queue.push_back(out_id);
            }
        }
    }

    /// Evaluates a PR diff against this inverted index with all TLA+-verified soundness guards.
    pub fn evaluate_pr(
        &self,
        base_sha: &str,
        pr_flags_fingerprint: &str,
        drift_changes: &[FileChange],
        pr_changes: &[FileChange],
        policy: &FastPathPolicy,
    ) -> FastPathResult {
        if self.flags_fingerprint != pr_flags_fingerprint {
            return FastPathResult::Fallback(FallbackReason::FlagsMismatch);
        }
        if self.index_sha.is_empty() || base_sha.is_empty() || self.index_sha == "HEAD" || base_sha == "HEAD" {
            return FastPathResult::Fallback(FallbackReason::UnauthenticatedRevision);
        }

        // Check drift between `index_sha` and `base_sha`.
        let widened_actions = if self.index_sha != base_sha {
            if !policy.allow_stale_drift_widening {
                return FastPathResult::Fallback(FallbackReason::StaleIndexWithoutWidening);
            }
            let mut drift_paths: Vec<&str> = Vec::with_capacity(drift_changes.len());
            for ch in drift_changes {
                if is_structural_path(&ch.path, &policy.extra_structural_paths) {
                    return FastPathResult::Fallback(FallbackReason::StructuralFileInDrift(
                        ch.path.clone(),
                    ));
                }
                if ch.kind != FileChangeKind::Modified {
                    if !(policy.allow_non_package_add_delete
                        && matches!(ch.kind, FileChangeKind::Added | FileChangeKind::Deleted)
                        && !self.is_inside_known_package(&ch.path))
                    {
                        return FastPathResult::Fallback(FallbackReason::NonModifyInDrift(
                            ch.kind,
                            ch.path.clone(),
                        ));
                    }
                } else {
                    drift_paths.push(&ch.path);
                }
            }
            let empty = FxHashSet::default();
            let (dirty_actions, _) = self.query_impacted(&drift_paths, &empty);
            // A27: Every dirty `discovers_inputs` action must have declared-input coverage!
            if !self.includes_declared_inputs
                && dirty_actions.iter().any(|&aid| {
                    let act = &self.actions[aid];
                    act.discovers_inputs && act.declared_extra_dep_set_ids.is_empty()
                })
            {
                return FastPathResult::Fallback(FallbackReason::MissingDeclaredOverlay);
            }
            dirty_actions
        } else {
            FxHashSet::default()
        };

        // Validate PR diff entries.
        let mut pr_paths: Vec<&str> = Vec::with_capacity(pr_changes.len());
        for ch in pr_changes {
            if is_structural_path(&ch.path, &policy.extra_structural_paths) {
                return FastPathResult::Fallback(FallbackReason::StructuralFileInPr(
                    ch.path.clone(),
                ));
            }
            if ch.kind != FileChangeKind::Modified {
                if !(policy.allow_non_package_add_delete
                    && matches!(ch.kind, FileChangeKind::Added | FileChangeKind::Deleted)
                    && !self.is_inside_known_package(&ch.path))
                {
                    return FastPathResult::Fallback(FallbackReason::NonModifyInPr(
                        ch.kind,
                        ch.path.clone(),
                    ));
                }
                continue;
            }
            if policy.fallback_on_zero_hit_known_source
                && !self.path_to_artifacts.contains_key(&ch.path)
                && self.known_source_files.contains(&ch.path)
            {
                return FastPathResult::Fallback(FallbackReason::UnknownSourceFileMiss(
                    ch.path.clone(),
                ));
            }
            pr_paths.push(&ch.path);
        }

        let (_, targets) = self.query_impacted(&pr_paths, &widened_actions);
        FastPathResult::FastPath {
            targets,
            widened_actions: widened_actions.len(),
        }
    }

    fn is_inside_known_package(&self, rel_path: &str) -> bool {
        let mut dir = Path::new(rel_path).parent();
        while let Some(d) = dir {
            let s = d.to_string_lossy();
            if self.known_packages.contains(s.as_ref()) {
                return true;
            }
            dir = d.parent();
        }
        false
    }
}

/// Runs `bazel aquery --noshow_progress --output=streamed_proto --noinclude_commandline`
/// and streams the output directly into an `InvertedActionIndex`.
pub fn query_action_index(
    bazel_bin: &str,
    workspace_path: &Path,
    expr: &str,
    include_pruned_inputs: bool,
    extra_flags: &[String],
    index_sha: &str,
    flags_fingerprint: &str,
) -> Result<InvertedActionIndex> {
    // R2-#5 & R4-#4: Reject flags that strip artifact/pruned-input edges and append authoritative
    // flags LAST so Bazel can never silently emit an action graph missing input/output artifacts.
    if extra_flags
        .iter()
        .any(|f| f == "--noinclude_artifacts" || f == "--include_artifacts=false")
    {
        bail!("conflicting --noinclude_artifacts flag: reverse index requires action artifacts");
    }
    if include_pruned_inputs
        && extra_flags
            .iter()
            .any(|f| f == "--noinclude_pruned_inputs" || f == "--include_pruned_inputs=false")
    {
        bail!("conflicting --noinclude_pruned_inputs flag when declared inputs are required");
    }
    let mut cmd = Command::new(bazel_bin);
    cmd.current_dir(workspace_path)
        .arg("aquery")
        .arg("--noshow_progress")
        .arg("--output=streamed_proto")
        .arg("--noinclude_commandline");
    for f in extra_flags {
        cmd.arg(f);
    }
    cmd.arg("--include_artifacts");
    cmd.arg(if include_pruned_inputs {
        "--include_pruned_inputs"
    } else {
        "--noinclude_pruned_inputs"
    });
    cmd.arg(expr);
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());

    let mut child = cmd
        .spawn()
        .with_context(|| format!("failed to spawn `{bazel_bin} aquery`"))?;
    let stdout = child.stdout.take().context("failed to capture aquery stdout")?;
    // Drain stderr concurrently on a bounded background thread so verbose Bazel output
    // can never deadlock the pipe while we stream stdout.
    let stderr_handle = child.stderr.take().map(|mut err| {
        std::thread::spawn(move || {
            use std::io::Read as _;
            let mut buf = Vec::new();
            let mut chunk = [0u8; 8192];
            while let Ok(n) = err.read(&mut chunk) {
                if n == 0 {
                    break;
                }
                let rem = MAX_AQUERY_STDERR_BYTES.saturating_sub(buf.len());
                if rem > 0 {
                    buf.extend_from_slice(&chunk[..n.min(rem)]);
                }
            }
            buf
        })
    });
    let reader = BufReader::with_capacity(1024 * 1024, stdout);
    let decode_res = InvertedActionIndex::from_streamed_proto(reader, index_sha, flags_fingerprint);
    let mut idx = match decode_res {
        Ok(idx) => idx,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            if let Some(h) = stderr_handle {
                let _ = h.join();
            }
            return Err(e).context("failed to decode streamed_proto from bazel aquery");
        }
    };
    let status = child.wait()?;
    let stderr_bytes = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    if !status.success() {
        let stderr = String::from_utf8_lossy(&stderr_bytes);
        bail!(
            "bazel aquery failed with status {}:\n{}",
            status,
            stderr.trim()
        );
    }
    idx.includes_declared_inputs = include_pruned_inputs;
    Ok(idx)
}

fn resolve_fragment(
    id: u32,
    fragments: &FxHashMap<u32, (String, u32)>,
    memo: &mut FxHashMap<u32, String>,
) -> String {
    if let Some(existing) = memo.get(&id) {
        return existing.clone();
    }
    // Iterative resolution with cycle detection (prevents stack overflow on malformed graphs).
    let mut chain: Vec<u32> = Vec::new();
    let mut visiting: FxHashSet<u32> = FxHashSet::default();
    let mut cur = id;
    while cur != 0 && !memo.contains_key(&cur) {
        if !visiting.insert(cur) {
            break; // Cycle detected -> break cleanly.
        }
        let Some((_, parent_id)) = fragments.get(&cur) else {
            break;
        };
        chain.push(cur);
        cur = *parent_id;
    }
    for &fid in chain.iter().rev() {
        let Some((label, parent_id)) = fragments.get(&fid) else {
            continue;
        };
        let full = if *parent_id == 0 {
            label.clone()
        } else if let Some(parent) = memo.get(parent_id) {
            if parent.is_empty() {
                label.clone()
            } else {
                format!("{parent}/{label}")
            }
        } else {
            label.clone()
        };
        memo.insert(fid, full);
    }
    memo.get(&id).cloned().unwrap_or_default()
}

fn package_from_label(label: &str) -> Option<&str> {
    let rest = label
        .strip_prefix("@@//")
        .or_else(|| label.strip_prefix("@//"))
        .or_else(|| label.strip_prefix("//"))?;
    let (pkg, _) = rest.split_once(':').unwrap_or((rest, ""));
    Some(pkg)
}

fn is_workspace_source_execpath(path: &str) -> bool {
    !path.is_empty()
        && !path.starts_with("bazel-out/")
        && !path.starts_with("external/")
        && !path.starts_with("../")
}

fn is_non_spawn_mnemonic(m: &str) -> bool {
    matches!(
        m,
        "TemplateExpand"
            | "FileWrite"
            | "SourceSymlinkManifest"
            | "SymlinkTree"
            | "Symlink"
            | "ExecutableSymlink"
            | "SolibSymlink"
            | "Middleman"
            | "BazelWorkspaceStatusAction"
    )
}

pub fn is_structural_path(path: &str, extra: &FxHashSet<String>) -> bool {
    let extra_vec: Vec<String> = extra.iter().cloned().collect();
    let norm = path.replace('\\', "/");
    let norm = norm.trim_start_matches("./");
    norm == "MODULE.bazel.lock"
        || crate::tcb::is_build_file(norm)
        || crate::tcb::is_bzl_file(norm)
        || crate::tcb::is_root_global(norm, &extra_vec)
}
