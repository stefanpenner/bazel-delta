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
use std::io::{self, BufRead};
use std::path::Path;
use std::process::Command;

use anyhow::{Result, bail};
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

pub use crate::git::{FileChange, FileChangeKind};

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
            if let Some(pkg) = crate::label::package_of(label) {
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

        // Build forward depset adjacency ONCE for `declared` and preserve its `DepSetOfFiles` DAG
        // under collision-free synthetic IDs instead of flattening `O(actions * shared_files)`.
        let (ds_children, ds_arts) = declared.build_forward_depset_maps();
        let declared_trees: FxHashSet<&str> = declared
            .tree_artifact_prefixes
            .iter()
            .map(|(p, _)| p.as_str())
            .collect();
        let mut existing_trees: FxHashSet<(String, u32)> =
            self.tree_artifact_prefixes.iter().cloned().collect();

        // Collect matched discovering actions and all `declared` depsets reachable from them.
        let mut matched: Vec<(&IndexedAction, &[usize])> = Vec::new();
        let mut reachable_ds: FxHashSet<u32> = FxHashSet::default();
        let mut q: VecDeque<u32> = VecDeque::new();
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
            matched.push((d_act, self_indices.as_slice()));
            for &ds in &d_act.input_dep_set_ids {
                if reachable_ds.insert(ds) {
                    q.push_back(ds);
                }
            }
        }
        while let Some(ds) = q.pop_front() {
            if let Some(children) = ds_children.get(&ds) {
                for &c in children {
                    if reachable_ds.insert(c) {
                        q.push_back(c);
                    }
                }
            }
        }
        if reachable_ds.is_empty() {
            return;
        }

        // Determine which reachable declared depsets contain at least one artifact (directly or
        // transitively) so empty actions do not falsely mark `declared_extra_dep_set_ids`.
        let mut ds_nonempty: FxHashSet<u32> = FxHashSet::default();
        let mut nonempty_q: VecDeque<u32> = VecDeque::new();
        for &ds in &reachable_ds {
            if ds_arts.get(&ds).is_some_and(|a| !a.is_empty()) && ds_nonempty.insert(ds) {
                nonempty_q.push_back(ds);
            }
        }
        while let Some(child) = nonempty_q.pop_front() {
            if let Some(parents) = declared.depset_to_parents.get(&child) {
                for &p in parents {
                    if reachable_ds.contains(&p) && ds_nonempty.insert(p) {
                        nonempty_q.push_back(p);
                    }
                }
            }
        }

        // Allocate collision-free synthetic depset IDs (high bit set) for non-empty reachable DAG.
        let mut next_synth_ds = 0x8000_0000u32;
        for &id in self
            .depset_to_parents
            .keys()
            .chain(self.depset_to_actions.keys())
            .chain(self.declared_depset_to_actions.keys())
        {
            if id >= next_synth_ds {
                next_synth_ds = id.saturating_add(1);
            }
        }
        let mut sorted_ds: Vec<u32> = ds_nonempty.iter().copied().collect();
        sorted_ds.sort_unstable();
        let mut decl_to_synth: FxHashMap<u32, u32> =
            FxHashMap::with_capacity_and_hasher(sorted_ds.len(), Default::default());
        for d_ds in sorted_ds {
            let s_ds = next_synth_ds;
            next_synth_ds = next_synth_ds.saturating_add(1);
            decl_to_synth.insert(d_ds, s_ds);
        }

        // Copy direct artifact -> depset and child -> parent depset edges ONCE per reachable depset.
        for (&d_ds, &s_ds) in &decl_to_synth {
            if let Some(arts) = ds_arts.get(&d_ds) {
                for &d_art in arts {
                    let Some(p) = declared.artifact_paths.get(&d_art) else {
                        continue;
                    };
                    let art_ids = self.ensure_artifact_ids_for_path(p);
                    for art_id in art_ids {
                        if declared_trees.contains(p.as_str())
                            && existing_trees.insert((p.clone(), art_id))
                        {
                            self.tree_artifact_prefixes.push((p.clone(), art_id));
                        }
                        self.artifact_to_depsets
                            .entry(art_id)
                            .or_default()
                            .push(s_ds);
                    }
                }
            }
            if let Some(children) = ds_children.get(&d_ds) {
                for &d_child in children {
                    if let Some(&s_child) = decl_to_synth.get(&d_child) {
                        self.depset_to_parents
                            .entry(s_child)
                            .or_default()
                            .push(s_ds);
                    }
                }
            }
        }

        // Wire matched discovering actions to their remapped top-level declared depsets.
        for (d_act, self_indices) in matched {
            let mut root_s_ds: Vec<u32> = d_act
                .input_dep_set_ids
                .iter()
                .filter_map(|d_ds| decl_to_synth.get(d_ds).copied())
                .collect();
            root_s_ds.sort_unstable();
            root_s_ds.dedup();
            if root_s_ds.is_empty() {
                continue;
            }
            for &s_ds in &root_s_ds {
                let entry = self.declared_depset_to_actions.entry(s_ds).or_default();
                for &self_idx in self_indices {
                    entry.push(self_idx);
                    self.actions[self_idx].declared_extra_dep_set_ids.push(s_ds);
                }
            }
        }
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
    let (mut idx, _) = crate::bazel::run_streaming(&mut cmd, "bazel aquery", false, |out| {
        Ok(InvertedActionIndex::from_streamed_proto(out, index_sha, flags_fingerprint)?)
    })?;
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
