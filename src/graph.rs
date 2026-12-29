//! Compact, cache-friendly Bazel build graph for supermassive repositories.
//!
//! Stores targets in flat `Vec`s indexed by `NodeId(u32)` with interned labels,
//! rule classes, and tags. Supports:
//! - Streaming ingestion directly from `StreamedProtoReader`
//! - Cycle-safe topological layering via Tarjan's Strongly Connected Components
//! - Parallel-ready level-by-level bottom-up traversal for Merkle-DAG hashing
//! - Fast reverse-dependency (`rdeps`) BFS for direct changed-file target determination

use std::collections::VecDeque;
use std::io::{self, BufRead};
use std::path::PathBuf;

use prost::Message;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::intern::{StringInterner, Sym};
use crate::label::{normalize_label, parse_label, path_from_location};
use crate::proto::{
    Attribute, Configuration, CqueryResult, Rule, StreamedCqueryReader, StreamedProtoReader,
    Target, attribute::Discriminator as AttributeDiscriminator, target_type,
};

/// Compact 32-bit node index into `BuildGraph::nodes`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Target kind matching Bazel's `Target.Discriminator`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TargetKind {
    Rule,
    SourceFile,
    GeneratedFile,
    PackageGroup,
    EnvironmentGroup,
    /// Referenced as a dependency by another target, but not itself emitted in the query stream.
    ExternalStub,
}

impl TargetKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            TargetKind::Rule => "rule",
            TargetKind::SourceFile => "source_file",
            TargetKind::GeneratedFile => "generated_file",
            TargetKind::PackageGroup => "package_group",
            TargetKind::EnvironmentGroup => "environment_group",
            TargetKind::ExternalStub => "external_stub",
        }
    }
}

/// Compact representation of a single Bazel target node.
#[derive(Debug, Clone)]
pub struct TargetNode {
    pub id: NodeId,
    pub label: Sym,
    pub kind: TargetKind,
    /// Interned rule class (e.g. `rust_library`, `cc_test`), if `kind == Rule`.
    pub rule_class: Option<Sym>,
    /// Interned tags from the `tags` attribute.
    pub tags: Vec<Sym>,
    /// BLAKE3 digest of the target's own metadata (rule class, sorted attributes, generator, etc.).
    pub intrinsic_hash: [u8; 32],
    /// Filesystem path to hash for `SourceFile` targets (from `location` or workspace-relative label).
    pub source_path: Option<PathBuf>,
    /// Direct dependencies (outgoing edges).
    pub deps: Vec<NodeId>,
}

/// Compact Bazel dependency graph with Compressed Sparse Row (CSR) reverse edges.
#[derive(Debug, Default)]
pub struct BuildGraph {
    pub interner: StringInterner,
    pub nodes: Vec<TargetNode>,
    pub label_to_node: FxHashMap<Sym, NodeId>,
    /// Maps workspace-relative file paths (normalized with `/`) to their `SourceFile` `NodeId`.
    pub path_to_source_node: FxHashMap<String, NodeId>,
    /// Maps workspace-relative symlink referent paths (file or directory prefix) to the
    /// symlink `SourceFile` `NodeId`s that point to them (R2-#9).
    pub symlink_referent_to_nodes: FxHashMap<String, Vec<NodeId>>,
    /// CSR offsets for reverse dependencies (`rdeps_offsets.len() == nodes.len() + 1`).
    pub rdeps_offsets: Vec<u32>,
    /// Flat CSR array of reverse dependency `NodeId` raw u32 values.
    pub rdeps_edges: Vec<u32>,
    /// Per-node sorted multi-configuration intrinsic digests (only allocated for multi-config cquery targets).
    multi_config_hashes: FxHashMap<NodeId, Vec<[u8; 32]>>,
    /// True iff this graph came from a partial `--keep_going` Bazel exit (code 3).
    pub partial_keep_going: bool,
}

impl BuildGraph {
    pub fn with_capacity(estimated_targets: usize) -> Self {
        Self {
            interner: StringInterner::with_capacity(estimated_targets * 2),
            nodes: Vec::with_capacity(estimated_targets),
            label_to_node: FxHashMap::with_capacity_and_hasher(
                estimated_targets,
                Default::default(),
            ),
            path_to_source_node: FxHashMap::with_capacity_and_hasher(
                estimated_targets / 2,
                Default::default(),
            ),
            symlink_referent_to_nodes: FxHashMap::default(),
            rdeps_offsets: Vec::new(),
            rdeps_edges: Vec::new(),
            multi_config_hashes: FxHashMap::default(),
            partial_keep_going: false,
        }
    }

    /// Streams all targets from a `StreamedProtoReader` into a compact `BuildGraph`,
    /// decoding protobuf frames in parallel batches across Rayon workers.
    pub fn from_streamed_proto<R: BufRead>(
        reader: &mut StreamedProtoReader<R>,
        workspace_root: Option<&std::path::Path>,
    ) -> io::Result<Self> {
        Self::from_streamed_proto_with_options(reader, workspace_root, false)
    }

    /// Streams targets from `bazel query --output=streamed_proto` for metadata-only consumers
    /// (such as `index-skr1`) without computing per-target BLAKE3 `intrinsic_hash` digests.
    pub fn from_streamed_proto_metadata_only<R: BufRead>(
        reader: &mut StreamedProtoReader<R>,
        workspace_root: Option<&std::path::Path>,
    ) -> io::Result<Self> {
        Self::from_streamed_proto_with_options(reader, workspace_root, true)
    }

    fn from_streamed_proto_with_options<R: BufRead>(
        reader: &mut StreamedProtoReader<R>,
        workspace_root: Option<&std::path::Path>,
        skip_intrinsic_hash: bool,
    ) -> io::Result<Self> {
        let mut graph = Self::with_capacity(4096);
        let mut raw_batch: Vec<Vec<u8>> = Vec::with_capacity(1024);

        loop {
            let n = reader.read_raw_batch(1024, &mut raw_batch)?;
            if n == 0 {
                break;
            }
            let decoded: Vec<io::Result<Target>> = raw_batch
                .par_iter()
                .map(|buf| {
                    Target::decode(&buf[..])
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
                })
                .collect();
            for res in decoded {
                graph.ingest_target_with_options(res?, workspace_root, skip_intrinsic_hash);
            }
        }

        graph.resolve_source_stubs_and_symlinks(workspace_root);
        graph.link_build_subincludes(workspace_root);
        graph.build_reverse_edges();
        Ok(graph)
    }

    /// Streams configured targets from `bazel cquery --output=streamed_proto` into a `BuildGraph`,
    /// decoding chunks in parallel across Rayon workers.
    /// Uses `configured_rule_input` (resolved `select()` branches for the active platform/flags),
    /// mixes each target's configuration checksum into its intrinsic hash, and merges multi-config
    /// appearances of the same label order-independently.
    pub fn from_streamed_cquery<R: BufRead>(
        reader: &mut StreamedCqueryReader<R>,
        workspace_root: Option<&std::path::Path>,
    ) -> io::Result<Self> {
        Self::from_streamed_cquery_with_options(reader, workspace_root, false)
    }

    /// Lightweight variant of `from_streamed_cquery` for direct `cquery -> TGR1` indexing: skips
    /// computing rule/file `intrinsic_hash` digests while retaining `configured_rule_input`,
    /// `rule_class`, `tags`, `SourceFile` symlink resolution, and reverse edges.
    pub fn from_streamed_cquery_metadata_only<R: BufRead>(
        reader: &mut StreamedCqueryReader<R>,
        workspace_root: Option<&std::path::Path>,
    ) -> io::Result<Self> {
        Self::from_streamed_cquery_with_options(reader, workspace_root, true)
    }

    fn from_streamed_cquery_with_options<R: BufRead>(
        reader: &mut StreamedCqueryReader<R>,
        workspace_root: Option<&std::path::Path>,
        skip_intrinsic_hash: bool,
    ) -> io::Result<Self> {
        let mut graph = Self::with_capacity(4096);
        let mut configs: FxHashMap<u32, Configuration> = FxHashMap::default();
        let mut pending_targets: Vec<crate::proto::ConfiguredTarget> = Vec::new();
        let mut raw_batch: Vec<Vec<u8>> = Vec::with_capacity(512);

        loop {
            let n = reader.read_raw_batch(512, &mut raw_batch)?;
            if n == 0 {
                break;
            }
            let decoded: Vec<io::Result<CqueryResult>> = raw_batch
                .par_iter()
                .map(|buf| {
                    CqueryResult::decode(&buf[..])
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
                })
                .collect();

            for res in decoded {
                let chunk = res?;
                for cfg in chunk.configurations {
                    if let Some(id) = cfg.id {
                        configs.insert(id, cfg);
                    }
                }
                pending_targets.extend(chunk.results);
            }
        }

        // Resolve all configuration references AFTER ingesting every Configuration frame so
        // forward-referenced `configuration_id`s are never dropped.
        for ct in pending_targets {
            let cfg_ref = ct
                .configuration_id
                .and_then(|id| configs.get(&id))
                .or(ct.configuration.as_ref());
            if let Some(target) = ct.target {
                graph.ingest_configured_target_with_options(
                    target,
                    cfg_ref,
                    None,
                    Some(&configs),
                    workspace_root,
                    skip_intrinsic_hash,
                );
            }
        }

        graph.resolve_source_stubs_and_symlinks(workspace_root);
        graph.link_build_subincludes(workspace_root);
        graph.build_reverse_edges();
        Ok(graph)
    }

    /// Promotes referenced main-repo `ExternalStub`s that exist on disk to `SourceFile`s
    /// (needed for narrower queries like `rdeps //p:lib` and `cquery //...`) AND records
    /// reverse symlink-referent aliases for any workspace symlink `SourceFile`s (R2-#9/#12).
    pub fn resolve_source_stubs_and_symlinks(&mut self, workspace_root: Option<&std::path::Path>) {
        let Some(root) = workspace_root else {
            return;
        };
        for i in 0..self.nodes.len() {
            if self.nodes[i].kind == TargetKind::ExternalStub {
                let label = self.interner.resolve(self.nodes[i].label);
                if let Some(parsed) = parse_label(label)
                    && let Some(rel) = parsed.to_workspace_rel_path()
                {
                    let full = root.join(&rel);
                    if std::fs::symlink_metadata(&full).is_ok() {
                        let rel_str = crate::label::posix_path(&rel.to_string_lossy()).into_owned();
                        self.nodes[i].kind = TargetKind::SourceFile;
                        self.nodes[i].source_path = Some(full);
                        self.path_to_source_node.insert(rel_str, NodeId(i as u32));
                    }
                }
            }
        }

        let Ok(canon_root) = std::fs::canonicalize(root) else {
            return;
        };
        // Cache whether each workspace-relative ancestor directory contains any symlink component
        // so regular non-symlink files do one `lstat` instead of `O(depth)` `lstat` + `canonicalize`.
        let mut dir_has_symlink: FxHashMap<PathBuf, bool> = FxHashMap::default();
        dir_has_symlink.insert(PathBuf::new(), false);

        for i in 0..self.nodes.len() {
            if self.nodes[i].kind != TargetKind::SourceFile {
                continue;
            }
            let Some(ref sp) = self.nodes[i].source_path else {
                continue;
            };
            let rel_under_root = sp
                .strip_prefix(root)
                .or_else(|_| sp.strip_prefix(&canon_root))
                .ok();
            let logical_rel = rel_under_root
                .map(|p| crate::label::posix_path(&p.to_string_lossy()).into_owned());

            if let Some(rel_p) = rel_under_root {
                let parent_has_sym = match rel_p.parent() {
                    Some(parent) => {
                        check_dir_has_symlink(root, parent, &mut dir_has_symlink)
                    }
                    None => false,
                };
                if !parent_has_sym
                    && std::fs::symlink_metadata(sp)
                        .is_ok_and(|m| !m.file_type().is_symlink())
                {
                    continue;
                }
            }

            // R4-#8 & #9: Walk component-by-component to catch BOTH directory-component symlinks
            // (`p/vendor/input.txt` where `p/vendor -> ../shared`) AND intermediate symlink chain
            // links (`p/input -> ../links/current -> ../data/a`), recording every referent path!
            let mut aliases = Vec::new();
            collect_symlink_aliases(root, &canon_root, sp, &mut aliases);
            if let Ok(resolved) = std::fs::canonicalize(sp)
                && let Ok(rel_target) = resolved.strip_prefix(&canon_root)
            {
                let rel_str = crate::label::posix_path(&rel_target.to_string_lossy()).into_owned();
                if !rel_str.is_empty() && !aliases.contains(&rel_str) {
                    aliases.push(rel_str);
                }
            }
            for alias in aliases {
                if logical_rel.as_deref() == Some(alias.as_str()) {
                    continue;
                }
                let entry = self.symlink_referent_to_nodes.entry(alias).or_default();
                let nid = NodeId(i as u32);
                if !entry.contains(&nid) {
                    entry.push(nid);
                }
            }
        }
    }

    /// Returns all `SourceFile` nodes directly matching `rel` OR pointing to `rel` (or an
    /// ancestor directory of `rel`) via a workspace symlink.
    pub fn source_nodes_for_path(&self, rel: &str) -> Vec<NodeId> {
        let rel = &*crate::label::posix_path(rel);
        let mut out = Vec::new();
        if let Some(&id) = self.path_to_source_node.get(rel) {
            out.push(id);
        }
        if !self.symlink_referent_to_nodes.is_empty() {
            if let Some(ids) = self.symlink_referent_to_nodes.get(rel) {
                out.extend_from_slice(ids);
            }
            let mut cur = rel;
            while let Some((dir, _)) = cur.rsplit_once('/') {
                if let Some(ids) = self.symlink_referent_to_nodes.get(dir) {
                    out.extend_from_slice(ids);
                }
                cur = dir;
            }
        }
        out
    }

    /// Links every main-repo `Rule` in package `pkg` to the `.bzl` `subinclude` nodes
    /// loaded by `pkg/BUILD` or `pkg/BUILD.bazel` (without linking to the `BUILD` file itself).
    ///
    /// This gives exact `.bzl` invalidation in both `reverse_deps` and Merkle-DAG hashing
    /// (including Starlark rule `_impl` changes that do not alter attributes), while keeping
    /// untouched rules' hashes stable when unrelated rules in `pkg/BUILD.bazel` are edited.
    pub fn link_build_subincludes(&mut self, workspace_root: Option<&std::path::Path>) {
        let mut pkg_subincludes: FxHashMap<String, Vec<NodeId>> = FxHashMap::default();
        let mut maybe_stubs: Vec<NodeId> = Vec::new();

        for node in &self.nodes {
            if node.kind != TargetKind::SourceFile || node.deps.is_empty() {
                continue;
            }
            let lbl = self.interner.resolve(node.label);
            let Some(parsed) = parse_label(lbl) else {
                continue;
            };
            if !parsed.is_main_repo() || !matches!(parsed.name, "BUILD" | "BUILD.bazel") {
                continue;
            }
            maybe_stubs.extend(node.deps.iter().copied());
            pkg_subincludes
                .entry(parsed.package.to_owned())
                .or_default()
                .extend(node.deps.iter().copied());
        }

        if pkg_subincludes.is_empty() {
            return;
        }

        // Resolve any main-repo `.bzl` subinclude nodes that remained `ExternalStub`
        // (e.g. when querying a narrower scope than `//...:*`) so both `path_to_source_node`
        // and file-content hashing see them on disk.
        if let Some(root) = workspace_root {
            for dep_id in maybe_stubs {
                let idx = dep_id.0 as usize;
                if self.nodes[idx].kind == TargetKind::ExternalStub {
                    let lbl = self.interner.resolve(self.nodes[idx].label);
                    if let Some(parsed) = parse_label(lbl) {
                        if let Some(rel) = parsed.to_workspace_rel_path() {
                            let full = root.join(&rel);
                            if full.is_file() {
                                let rel_str = crate::label::posix_path(&rel.to_string_lossy()).into_owned();
                                self.nodes[idx].kind = TargetKind::SourceFile;
                                self.nodes[idx].source_path = Some(full);
                                self.path_to_source_node.insert(rel_str, dep_id);
                            }
                        }
                    }
                }
            }
        }

        for subs in pkg_subincludes.values_mut() {
            subs.sort_unstable();
            subs.dedup();
        }

        for i in 0..self.nodes.len() {
            if self.nodes[i].kind != TargetKind::Rule {
                continue;
            }
            let lbl = self.interner.resolve(self.nodes[i].label);
            let Some(parsed) = parse_label(lbl) else {
                continue;
            };
            if !parsed.is_main_repo() {
                continue;
            }
            let Some(subs) = pkg_subincludes.get(parsed.package) else {
                continue;
            };
            let self_id = NodeId(i as u32);
            let deps = &mut self.nodes[i].deps;
            deps.extend(subs.iter().copied().filter(|&d| d != self_id));
            deps.sort_unstable();
            deps.dedup();
        }
    }

    pub fn ingest_configured_target(
        &mut self,
        target: Target,
        cfg: Option<&Configuration>,
        fallback_checksum: Option<&str>,
        workspace_root: Option<&std::path::Path>,
    ) {
        self.ingest_configured_target_with_configs(target, cfg, fallback_checksum, None, workspace_root);
    }

    pub fn ingest_configured_target_with_configs(
        &mut self,
        target: Target,
        cfg: Option<&Configuration>,
        fallback_checksum: Option<&str>,
        all_configs: Option<&FxHashMap<u32, Configuration>>,
        workspace_root: Option<&std::path::Path>,
    ) {
        self.ingest_configured_target_with_options(
            target,
            cfg,
            fallback_checksum,
            all_configs,
            workspace_root,
            false,
        );
    }

    fn ingest_configured_target_with_options(
        &mut self,
        target: Target,
        cfg: Option<&Configuration>,
        fallback_checksum: Option<&str>,
        all_configs: Option<&FxHashMap<u32, Configuration>>,
        workspace_root: Option<&std::path::Path>,
        skip_intrinsic_hash: bool,
    ) {
        if target.r#type.unwrap_or(0) == target_type::RULE {
            if let Some(rule) = target.rule {
                self.ingest_rule(
                    rule,
                    true,
                    cfg,
                    fallback_checksum,
                    all_configs,
                    skip_intrinsic_hash,
                );
            }
        } else {
            self.ingest_target_with_options(target, workspace_root, skip_intrinsic_hash);
        }
    }

    /// Ensures a node exists for `label`, creating an `ExternalStub` if not yet seen.
    pub fn get_or_create_node(&mut self, raw_label: &str) -> NodeId {
        let norm = normalize_label(raw_label);
        let sym = self.interner.intern(norm.as_ref());
        if let Some(&id) = self.label_to_node.get(&sym) {
            return id;
        }
        let id = NodeId(self.nodes.len() as u32);
        let intrinsic_hash = *blake3::hash(norm.as_bytes()).as_bytes();
        self.nodes.push(TargetNode {
            id,
            label: sym,
            kind: TargetKind::ExternalStub,
            rule_class: None,
            tags: Vec::new(),
            intrinsic_hash,
            source_path: None,
            deps: Vec::new(),
        });
        self.label_to_node.insert(sym, id);
        id
    }

    /// Ingests a single decoded `blaze_query.Target`.
    pub fn ingest_target(&mut self, target: Target, workspace_root: Option<&std::path::Path>) {
        self.ingest_target_with_options(target, workspace_root, false);
    }

    fn ingest_target_with_options(
        &mut self,
        target: Target,
        workspace_root: Option<&std::path::Path>,
        skip_intrinsic_hash: bool,
    ) {
        match target.r#type.unwrap_or(0) {
            target_type::RULE => {
                if let Some(rule) = target.rule {
                    self.ingest_rule(rule, false, None, None, None, skip_intrinsic_hash);
                }
            }
            target_type::SOURCE_FILE => {
                if let Some(sf) = target.source_file {
                    let Some(name) = sf.name.as_deref() else {
                        return;
                    };
                    let id = self.get_or_create_node(name);

                    let intrinsic_hash = if skip_intrinsic_hash {
                        [0u8; 32]
                    } else {
                        let mut hasher = blake3::Hasher::new();
                        hasher.update(b"SOURCE_FILE\0");
                        hasher.update(
                            self.interner
                                .resolve(self.nodes[id.0 as usize].label)
                                .as_bytes(),
                        );
                        *hasher.finalize().as_bytes()
                    };

                    // Resolve filesystem path: prefer `location` if present (resolving relative
                    // `--relative_locations` paths against `workspace_root`), else workspace_root + rel_path.
                    let source_path = sf
                        .location
                        .as_deref()
                        .and_then(path_from_location)
                        .map(|p| {
                            if p.is_relative() {
                                match workspace_root {
                                    Some(root) => root.join(p),
                                    None => p.to_path_buf(),
                                }
                            } else {
                                p.to_path_buf()
                            }
                        })
                        .or_else(|| {
                            let parsed = parse_label(name)?;
                            let rel = parsed.to_workspace_rel_path()?;
                            Some(match workspace_root {
                                Some(root) => root.join(rel),
                                None => rel,
                            })
                        });

                    // Register workspace-relative path for fast changed-file -> target lookup.
                    if let Some(parsed) = parse_label(name) {
                        if let Some(rel) = parsed.to_workspace_rel_path() {
                            let rel_str = crate::label::posix_path(&rel.to_string_lossy()).into_owned();
                            self.path_to_source_node.insert(rel_str, id);
                        }
                    }

                    // Subincludes (`.bzl` files loaded by BUILD files) are dependencies of the BUILD source file!
                    let mut dep_ids = Vec::with_capacity(sf.subinclude.len());
                    for sub in &sf.subinclude {
                        dep_ids.push(self.get_or_create_node(sub));
                    }
                    dep_ids.sort_unstable();
                    dep_ids.dedup();

                    let node = &mut self.nodes[id.0 as usize];
                    node.kind = TargetKind::SourceFile;
                    node.intrinsic_hash = intrinsic_hash;
                    node.source_path = source_path;
                    node.deps = dep_ids;
                }
            }
            target_type::GENERATED_FILE => {
                if let Some(gf) = target.generated_file {
                    let Some(name) = gf.name.as_deref() else {
                        return;
                    };
                    let id = self.get_or_create_node(name);
                    let mut dep_ids = Vec::new();
                    if let Some(gen_rule) = gf.generating_rule.as_deref() {
                        dep_ids.push(self.get_or_create_node(gen_rule));
                    }
                    let mut hasher = blake3::Hasher::new();
                    hasher.update(b"GENERATED_FILE\0");
                    hasher.update(self.interner.resolve(self.nodes[id.0 as usize].label).as_bytes());
                    if let Some(gen_rule) = gf.generating_rule.as_deref() {
                        hasher.update(b"\0");
                        hasher.update(gen_rule.as_bytes());
                    }
                    let node = &mut self.nodes[id.0 as usize];
                    node.kind = TargetKind::GeneratedFile;
                    node.intrinsic_hash = *hasher.finalize().as_bytes();
                    node.deps = dep_ids;
                }
            }
            target_type::PACKAGE_GROUP => {
                if let Some(pg) = target.package_group {
                    let Some(name) = pg.name.as_deref() else {
                        return;
                    };
                    let id = self.get_or_create_node(name);
                    let mut dep_ids = Vec::with_capacity(pg.included_package_group.len());
                    for inc in &pg.included_package_group {
                        dep_ids.push(self.get_or_create_node(inc));
                    }
                    let mut hasher = blake3::Hasher::new();
                    hasher.update(b"PACKAGE_GROUP\0");
                    let mut pkgs = pg.contained_package;
                    pkgs.sort();
                    for p in &pkgs {
                        hasher.update(p.as_bytes());
                        hasher.update(b"\0");
                    }
                    let node = &mut self.nodes[id.0 as usize];
                    node.kind = TargetKind::PackageGroup;
                    node.intrinsic_hash = *hasher.finalize().as_bytes();
                    node.deps = dep_ids;
                }
            }
            target_type::ENVIRONMENT_GROUP => {
                if let Some(eg) = target.environment_group {
                    let Some(name) = eg.name.as_deref() else {
                        return;
                    };
                    let id = self.get_or_create_node(name);
                    let mut hasher = blake3::Hasher::new();
                    hasher.update(b"ENVIRONMENT_GROUP\0");
                    let mut envs = eg.environment;
                    envs.sort_unstable();
                    hasher.update(&(envs.len() as u64).to_le_bytes());
                    for e in &envs {
                        feed_str(&mut hasher, e);
                    }
                    let mut defaults = eg.default;
                    defaults.sort_unstable();
                    hasher.update(&(defaults.len() as u64).to_le_bytes());
                    for d in &defaults {
                        feed_str(&mut hasher, d);
                    }
                    let node = &mut self.nodes[id.0 as usize];
                    node.kind = TargetKind::EnvironmentGroup;
                    node.intrinsic_hash = *hasher.finalize().as_bytes();
                }
            }
            _ => {}
        }
    }

    fn ingest_rule(
        &mut self,
        rule: Rule,
        prefer_configured: bool,
        cfg: Option<&Configuration>,
        fallback_checksum: Option<&str>,
        all_configs: Option<&FxHashMap<u32, Configuration>>,
        skip_intrinsic_hash: bool,
    ) {
        let Some(name) = rule.name.as_deref() else {
            return;
        };
        let id = self.get_or_create_node(name);
        let rule_class_sym = rule.rule_class.as_deref().map(|rc| self.interner.intern(rc));

        let mut tags = Vec::new();
        for attr in &rule.attribute {
            if attr.name.as_deref() == Some("tags") {
                for t in &attr.string_list_value {
                    tags.push(self.interner.intern(t));
                }
            }
        }

        let mut intrinsic_hash = if skip_intrinsic_hash {
            [0u8; 32]
        } else {
            hash_rule_intrinsic(&rule)
        };
        if cfg.is_some() || fallback_checksum.is_some() {
            let mut h = blake3::Hasher::new();
            h.update(&intrinsic_hash);
            h.update(b"\0CFG\0");
            if let Some(cs) = cfg.and_then(|c| c.checksum.as_deref()).or(fallback_checksum) {
                h.update(cs.as_bytes());
            }
            h.update(b"\0");
            if let Some(plat) = cfg.and_then(|c| c.platform_name.as_deref()) {
                h.update(plat.as_bytes());
            }
            intrinsic_hash = *h.finalize().as_bytes();
        }

        // In cquery mode, Bazel evaluates `select()` into `configured_rule_input` and resolved
        // `LABEL` (3) / `LABEL_LIST` (6) attributes, whereas `rule_input` still contains all
        // unconfigured select() branches.
        let mut dep_ids = Vec::new();
        let mut cfg_edges: Vec<(String, String)> = Vec::new();
        if prefer_configured {
            for cri in &rule.configured_rule_input {
                if let Some(lbl) = cri.label.as_deref() {
                    let dep_id = self.get_or_create_node(lbl);
                    let norm_lbl = self.interner.resolve(self.nodes[dep_id.0 as usize].label).to_owned();
                    let child_cfg = cri
                        .configuration_checksum
                        .as_deref()
                        .or_else(|| {
                            cri.configuration_id
                                .and_then(|cid| all_configs?.get(&cid)?.checksum.as_deref())
                        })
                        .map(str::to_owned)
                        .or_else(|| cri.configuration_id.map(|cid| format!("id:{cid}")))
                        .unwrap_or_default();
                    cfg_edges.push((norm_lbl, child_cfg));
                    if dep_id != id {
                        dep_ids.push(dep_id);
                    }
                }
            }
            for attr in &rule.attribute {
                let Some(disc) = attr.discriminator() else {
                    continue;
                };
                // Exhaustive match over `blaze_query.Attribute.Discriminator` from
                // `proto/build.proto` so no label-bearing attribute type can be missed.
                match disc {
                    AttributeDiscriminator::Label => {
                        if let Some(lbl) = attr.string_value.as_deref()
                            && (lbl.starts_with("//") || lbl.starts_with('@'))
                        {
                            let dep_id = self.get_or_create_node(lbl);
                            let norm_lbl = self
                                .interner
                                .resolve(self.nodes[dep_id.0 as usize].label)
                                .to_owned();
                            cfg_edges.push((norm_lbl, String::new()));
                            if dep_id != id {
                                dep_ids.push(dep_id);
                            }
                        }
                    }
                    AttributeDiscriminator::LabelList => {
                        for lbl in &attr.string_list_value {
                            if lbl.starts_with("//") || lbl.starts_with('@') {
                                let dep_id = self.get_or_create_node(lbl);
                                let norm_lbl = self
                                    .interner
                                    .resolve(self.nodes[dep_id.0 as usize].label)
                                    .to_owned();
                                cfg_edges.push((norm_lbl, String::new()));
                                if dep_id != id {
                                    dep_ids.push(dep_id);
                                }
                            }
                        }
                    }
                    AttributeDiscriminator::LabelListDict => {
                        // Real Bazel `build.proto` encodes `LABEL_LIST_DICT` entries in
                        // `string_list_dict_value` (tag 11); also check `label_list_dict_value`
                        // (tag 10) for compatibility with synthetic proto fixtures.
                        for lbl in attr
                            .string_list_dict_value
                            .iter()
                            .flat_map(|e| e.value.iter())
                            .chain(
                                attr.label_list_dict_value
                                    .iter()
                                    .flat_map(|e| e.value.iter()),
                            )
                        {
                            if lbl.starts_with("//") || lbl.starts_with('@') {
                                let dep_id = self.get_or_create_node(lbl);
                                let norm_lbl = self
                                    .interner
                                    .resolve(self.nodes[dep_id.0 as usize].label)
                                    .to_owned();
                                cfg_edges.push((norm_lbl, String::new()));
                                if dep_id != id {
                                    dep_ids.push(dep_id);
                                }
                            }
                        }
                    }
                    AttributeDiscriminator::LabelDictUnary => {
                        for e in &attr.label_dict_unary_value {
                            if let Some(lbl) = e.value.as_deref()
                                && (lbl.starts_with("//") || lbl.starts_with('@'))
                            {
                                let dep_id = self.get_or_create_node(lbl);
                                let norm_lbl = self
                                    .interner
                                    .resolve(self.nodes[dep_id.0 as usize].label)
                                    .to_owned();
                                cfg_edges.push((norm_lbl, String::new()));
                                if dep_id != id {
                                    dep_ids.push(dep_id);
                                }
                            }
                        }
                    }
                    AttributeDiscriminator::LabelKeyedStringDict => {
                        for e in &attr.label_keyed_string_dict_value {
                            if let Some(lbl) = e.key.as_deref()
                                && (lbl.starts_with("//") || lbl.starts_with('@'))
                            {
                                let dep_id = self.get_or_create_node(lbl);
                                let norm_lbl = self
                                    .interner
                                    .resolve(self.nodes[dep_id.0 as usize].label)
                                    .to_owned();
                                cfg_edges.push((norm_lbl, String::new()));
                                if dep_id != id {
                                    dep_ids.push(dep_id);
                                }
                            }
                        }
                    }
                    AttributeDiscriminator::FilesetEntryList => {
                        for e in &attr.fileset_list_value {
                            if let Some(lbl) = e.source.as_deref()
                                && (lbl.starts_with("//") || lbl.starts_with('@'))
                            {
                                let dep_id = self.get_or_create_node(lbl);
                                let norm_lbl = self
                                    .interner
                                    .resolve(self.nodes[dep_id.0 as usize].label)
                                    .to_owned();
                                cfg_edges.push((norm_lbl, String::new()));
                                if dep_id != id {
                                    dep_ids.push(dep_id);
                                }
                            }
                            for lbl in &e.file {
                                if lbl.starts_with("//") || lbl.starts_with('@') {
                                    let dep_id = self.get_or_create_node(lbl);
                                    let norm_lbl = self
                                        .interner
                                        .resolve(self.nodes[dep_id.0 as usize].label)
                                        .to_owned();
                                    cfg_edges.push((norm_lbl, String::new()));
                                    if dep_id != id {
                                        dep_ids.push(dep_id);
                                    }
                                }
                            }
                        }
                    }
                    AttributeDiscriminator::Integer
                    | AttributeDiscriminator::String
                    | AttributeDiscriminator::Output
                    | AttributeDiscriminator::StringList
                    | AttributeDiscriminator::OutputList
                    | AttributeDiscriminator::DistributionSet
                    | AttributeDiscriminator::License
                    | AttributeDiscriminator::StringDict
                    | AttributeDiscriminator::StringListDict
                    | AttributeDiscriminator::Boolean
                    | AttributeDiscriminator::Tristate
                    | AttributeDiscriminator::IntegerList
                    | AttributeDiscriminator::DeprecatedStringDictUnary
                    | AttributeDiscriminator::Unknown
                    | AttributeDiscriminator::SelectorList => {}
                }
            }
        } else {
            dep_ids.reserve(rule.rule_input.len());
            for inp in &rule.rule_input {
                let dep_id = self.get_or_create_node(inp);
                if dep_id != id {
                    dep_ids.push(dep_id);
                }
            }
        }
        dep_ids.sort_unstable();
        dep_ids.dedup();

        // In cquery mode, fold sorted `(normalized_dep_label, child_cfg_checksum)` pairs into
        // this configuration's intrinsic hash so swapping child configs (R2-#7) or swapping
        // edges across configurations (A17b) always changes the target digest!
        if prefer_configured {
            cfg_edges.sort_unstable();
            cfg_edges.dedup();
            let mut h = blake3::Hasher::new();
            h.update(&intrinsic_hash);
            h.update(b"\0CFG_DEPS\0");
            h.update(&(cfg_edges.len() as u64).to_le_bytes());
            for (dl, cc) in &cfg_edges {
                h.update(&(dl.len() as u64).to_le_bytes());
                h.update(dl.as_bytes());
                h.update(&(cc.len() as u64).to_le_bytes());
                h.update(cc.as_bytes());
            }
            intrinsic_hash = *h.finalize().as_bytes();
        }

        let node = &mut self.nodes[id.0 as usize];
        if prefer_configured && node.kind == TargetKind::Rule {
            // Multi-configuration target (e.g. exec + target): fold sorted per-config digests
            // injectively (never XOR, which cancels duplicate records!) and union tags + deps.
            let entry = self
                .multi_config_hashes
                .entry(id)
                .or_insert_with(|| vec![node.intrinsic_hash]);
            entry.push(intrinsic_hash);
            entry.sort_unstable();
            let mut mh = blake3::Hasher::new();
            mh.update(b"MULTI_CFG\0");
            mh.update(&(entry.len() as u64).to_le_bytes());
            for d in entry.iter() {
                mh.update(d);
            }
            node.intrinsic_hash = *mh.finalize().as_bytes();
            for t in tags {
                if !node.tags.contains(&t) {
                    node.tags.push(t);
                }
            }
            node.deps.extend(dep_ids);
            node.deps.sort_unstable();
            node.deps.dedup();
        } else {
            node.kind = TargetKind::Rule;
            node.rule_class = rule_class_sym;
            node.tags = tags;
            node.intrinsic_hash = intrinsic_hash;
            node.deps = dep_ids;
        }
    }

    /// Builds Compressed Sparse Row (CSR) reverse-dependency index in two O(V + E) passes
    /// with a single flat allocation (eliminates N per-node `Vec` heap allocations).
    pub fn build_reverse_edges(&mut self) {
        let n = self.nodes.len();
        let mut counts = vec![0u32; n];
        let mut total_edges: usize = 0;

        for node in &self.nodes {
            for &dep in &node.deps {
                counts[dep.0 as usize] += 1;
                total_edges += 1;
            }
        }

        let mut offsets = vec![0u32; n + 1];
        for i in 0..n {
            offsets[i + 1] = offsets[i] + counts[i];
        }

        let mut cursor = offsets[..n].to_vec();
        let mut edges = vec![0u32; total_edges];
        for (i, node) in self.nodes.iter().enumerate() {
            let from = i as u32;
            for &dep in &node.deps {
                let d = dep.0 as usize;
                let pos = cursor[d] as usize;
                edges[pos] = from;
                cursor[d] += 1;
            }
        }

        self.rdeps_offsets = offsets;
        self.rdeps_edges = edges;
    }

    /// Returns the slice of direct reverse dependency node indices for `id` from the CSR index.
    #[inline]
    pub fn rdeps_of(&self, id: NodeId) -> &[u32] {
        crate::tcb::csr_neighbors(&self.rdeps_offsets, &self.rdeps_edges, id.0 as usize)
    }

    #[inline]
    pub fn label_of(&self, id: NodeId) -> &str {
        self.interner.resolve(self.nodes[id.0 as usize].label)
    }

    #[inline]
    pub fn node_by_label(&self, label: &str) -> Option<NodeId> {
        let norm = normalize_label(label);
        let sym = self.interner.get(norm.as_ref())?;
        self.label_to_node.get(&sym).copied()
    }

    #[inline]
    pub fn rule_class_of(&self, id: NodeId) -> Option<&str> {
        self.nodes[id.0 as usize]
            .rule_class
            .map(|sym| self.interner.resolve(sym))
    }

    #[inline]
    pub fn has_tag(&self, id: NodeId, tag: &str) -> bool {
        self.nodes[id.0 as usize]
            .tags
            .iter()
            .any(|&sym| self.interner.resolve(sym) == tag)
    }

    /// Returns all main-repo `Rule` nodes belonging to `pkg` (without leading `//`).
    pub fn rules_in_package(&self, pkg: &str) -> Vec<NodeId> {
        let mut out = Vec::new();
        for (i, node) in self.nodes.iter().enumerate() {
            if node.kind != TargetKind::Rule {
                continue;
            }
            if let Some(parsed) = parse_label(self.interner.resolve(node.label)) {
                if parsed.is_main_repo() && parsed.package == pkg {
                    out.push(NodeId(i as u32));
                }
            }
        }
        out
    }

    /// Transitively expands `test_suite` labels through nested `test_suite` rules and returns
    /// all member rule `NodeId`s (excluding `test_suite` wrapper targets themselves).
    ///
    /// Used so explicit suites like `//rbe:verify_matrix` can include their affected `manual`
    /// member tests without pulling in unrelated `manual` targets or running the full suite.
    pub fn expand_suites(&self, suite_labels: &[String]) -> FxHashSet<NodeId> {
        let mut visited: FxHashSet<NodeId> = FxHashSet::default();
        let mut queue: VecDeque<NodeId> = VecDeque::new();
        let mut members: FxHashSet<NodeId> = FxHashSet::default();

        for raw in suite_labels {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(id) = self.node_by_label(trimmed) {
                if visited.insert(id) {
                    queue.push_back(id);
                }
            }
        }

        while let Some(curr) = queue.pop_front() {
            let node = &self.nodes[curr.0 as usize];
            if node.kind != TargetKind::Rule {
                continue;
            }
            if self.rule_class_of(curr) == Some("test_suite") {
                for &dep in &node.deps {
                    if visited.insert(dep) {
                        queue.push_back(dep);
                    }
                }
            } else {
                members.insert(curr);
            }
        }

        members
    }

    /// Computes all targets transitively depending on `seeds` (including `seeds` themselves)
    /// using the isolated TCB's cycle-safe CSR reverse BFS.
    pub fn reverse_deps(&self, seeds: &[NodeId]) -> Vec<NodeId> {
        let valid_seeds: Vec<u32> = seeds
            .iter()
            .map(|s| s.0)
            .filter(|&s| (s as usize) < self.nodes.len())
            .collect();
        crate::tcb::reverse_bfs_graph(
            &self.rdeps_offsets,
            &self.rdeps_edges,
            self.nodes.len(),
            &valid_seeds,
        )
        .expect("BuildGraph CSR invariant violated in reverse_deps")
        .into_iter()
        .map(NodeId)
        .collect()
    }

    /// Fast-path Kahn's topological layering for acyclic graphs (99.99% of Bazel graphs).
    /// Returns `None` if a cycle is detected so callers fall back to `topological_scc_levels()`.
    /// Eliminates N per-node `Vec<NodeId>` SCC wrapper allocations on acyclic graphs.
    pub fn topological_dag_levels(&self) -> Option<Vec<Vec<NodeId>>> {
        let n = self.nodes.len();
        if n == 0 {
            return Some(Vec::new());
        }

        let mut remaining_deps: Vec<u32> = self.nodes.iter().map(|node| node.deps.len() as u32).collect();
        let mut current = Vec::new();
        for (i, &deg) in remaining_deps.iter().enumerate() {
            if deg == 0 {
                current.push(NodeId(i as u32));
            }
        }

        let mut levels = Vec::new();
        let mut visited = 0usize;

        while !current.is_empty() {
            visited += current.len();
            let mut next = Vec::new();
            for &u in &current {
                for &parent in self.rdeps_of(u) {
                    let p = parent as usize;
                    remaining_deps[p] -= 1;
                    if remaining_deps[p] == 0 {
                        next.push(NodeId(parent));
                    }
                }
            }
            levels.push(current);
            current = next;
        }

        if visited == n { Some(levels) } else { None }
    }

    /// Computes strongly connected components (Tarjan's iterative algorithm, stack-overflow safe
    /// even on 1M+ node graphs) and groups SCCs into topological levels so each level can be
    /// hashed in parallel.
    pub fn topological_scc_levels(&self) -> Vec<Vec<Vec<NodeId>>> {
        let n = self.nodes.len();
        if n == 0 {
            return Vec::new();
        }

        let sccs = tarjan_scc_iterative(self);
        let num_sccs = sccs.len();

        let mut node_to_scc = vec![0usize; n];
        for (scc_id, comp) in sccs.iter().enumerate() {
            for &node in comp {
                node_to_scc[node.0 as usize] = scc_id;
            }
        }

        // Compute level of each SCC: level(scc) = 0 if no external deps, else 1 + max(level(dep_scc)).
        // Tarjan's algorithm outputs SCCs in reverse topological order (dependencies first!),
        // so a single forward pass computes exact levels in O(V + E).
        let mut scc_level = vec![0usize; num_sccs];
        let mut max_level = 0usize;
        let mut seen_dep_sccs = FxHashSet::default();

        for (scc_id, comp) in sccs.iter().enumerate() {
            seen_dep_sccs.clear();
            let mut lvl = 0usize;
            for &node in comp {
                for &dep in &self.nodes[node.0 as usize].deps {
                    let dep_scc = node_to_scc[dep.0 as usize];
                    if dep_scc != scc_id && seen_dep_sccs.insert(dep_scc) {
                        lvl = lvl.max(scc_level[dep_scc] + 1);
                    }
                }
            }
            scc_level[scc_id] = lvl;
            if lvl > max_level {
                max_level = lvl;
            }
        }

        let mut levels: Vec<Vec<Vec<NodeId>>> = vec![Vec::new(); max_level + 1];
        for (scc_id, comp) in sccs.into_iter().enumerate() {
            levels[scc_level[scc_id]].push(comp);
        }
        levels
    }
}

/// Iterative Tarjan's Strongly Connected Components algorithm.
/// Returns SCCs in topological dependency order (leaves first).
fn tarjan_scc_iterative(graph: &BuildGraph) -> Vec<Vec<NodeId>> {
    let n = graph.nodes.len();
    const UNVISITED: u32 = u32::MAX;

    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(n.min(4096));
    let mut call_stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(4096));
    let mut current_index: u32 = 0;
    let mut sccs: Vec<Vec<NodeId>> = Vec::new();

    for start in 0..n {
        if index[start] != UNVISITED {
            continue;
        }
        index[start] = current_index;
        lowlink[start] = current_index;
        current_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, next_edge)) = call_stack.last_mut() {
            let v_idx = *v;
            let deps = &graph.nodes[v_idx].deps;
            if *next_edge < deps.len() {
                let w = deps[*next_edge].0 as usize;
                *next_edge += 1;

                if index[w] == UNVISITED {
                    index[w] = current_index;
                    lowlink[w] = current_index;
                    current_index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v_idx] = lowlink[v_idx].min(index[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v_idx]);
                }
                if lowlink[v_idx] == index[v_idx] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(NodeId(w as u32));
                        if w == v_idx {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }

    sccs
}

#[inline]
fn feed_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

/// Memoized check for whether any component of workspace-relative directory `rel_dir`
/// is a symlink (or unreadable, failing closed to `true` so the full symlink walker runs).
fn check_dir_has_symlink(
    root: &std::path::Path,
    rel_dir: &std::path::Path,
    cache: &mut FxHashMap<PathBuf, bool>,
) -> bool {
    if let Some(&cached) = cache.get(rel_dir) {
        return cached;
    }
    let mut cur_rel = PathBuf::new();
    let mut has_sym = false;
    for comp in rel_dir.components() {
        let std::path::Component::Normal(s) = comp else {
            return true;
        };
        cur_rel.push(s);
        if let Some(&cached) = cache.get(&cur_rel) {
            has_sym |= cached;
            continue;
        }
        if !has_sym {
            has_sym = std::fs::symlink_metadata(root.join(&cur_rel))
                .map(|m| m.file_type().is_symlink())
                .unwrap_or(true);
        }
        cache.insert(cur_rel.clone(), has_sym);
    }
    has_sym
}

/// Walks `sp` component-by-component from `root` to record every workspace-internal symlink
/// encountered along the path (both directory-component symlinks like `p/vendor -> ../shared`
/// and intermediate symlink chains like `p/input -> ../links/current -> ../data/a`).
pub(crate) fn collect_symlink_aliases(
    root: &std::path::Path,
    canon_root: &std::path::Path,
    sp: &std::path::Path,
    out: &mut Vec<String>,
) {
    let Ok(rel) = sp
        .strip_prefix(root)
        .or_else(|_| sp.strip_prefix(canon_root))
    else {
        return;
    };
    let mut cur = root.to_path_buf();
    let mut rem: Vec<std::ffi::OsString> = rel
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(s) => Some(s.to_os_string()),
            _ => None,
        })
        .collect();
    let mut hops = 0usize;
    let mut idx = 0usize;
    while idx < rem.len() && hops < 32 {
        cur.push(&rem[idx]);
        let Ok(meta) = std::fs::symlink_metadata(&cur) else {
            break;
        };
        if meta.file_type().is_symlink() {
            hops += 1;
            // Record the intermediate symlink path itself (if inside workspace) so retargeting
            // an intermediate link in a chain invalidates the logical source node (R4-#9).
            if let Some(parent) = cur.parent()
                && let Ok(canon_parent) = std::fs::canonicalize(parent)
                && let Ok(rel_parent) = canon_parent.strip_prefix(canon_root)
                && let Some(fname) = cur.file_name()
            {
                let link_rel = crate::label::posix_path(&rel_parent.join(fname).to_string_lossy()).into_owned();
                if !link_rel.is_empty() && !out.contains(&link_rel) {
                    out.push(link_rel);
                }
            }
            let Ok(target) = std::fs::read_link(&cur) else {
                break;
            };
            // If the target itself resolves inside `canon_root`, record its path and keep walking
            // from its parent so multi-hop chains are completely traced.
            let parent_dir = cur.parent().unwrap_or(root);
            let resolved_prefix = if target.is_absolute() {
                Ok(target)
            } else {
                std::fs::canonicalize(parent_dir).map(|p| p.join(&target))
            };
            if let Ok(resolved_prefix) = resolved_prefix
                && let Some(norm) = normalize_lexical_under_root(&resolved_prefix, canon_root)
            {
                let mut rest_rel = norm;
                for tail in &rem[idx + 1..] {
                    rest_rel.push(tail);
                }
                let s = crate::label::posix_path(&rest_rel.to_string_lossy()).into_owned();
                if !s.is_empty() && !out.contains(&s) {
                    out.push(s);
                }
                cur = canon_root.to_path_buf();
                rem = rest_rel
                    .components()
                    .filter_map(|c| match c {
                        std::path::Component::Normal(x) => Some(x.to_os_string()),
                        _ => None,
                    })
                    .collect();
                idx = 0;
                continue;
            }
            break;
        }
        idx += 1;
    }
}

fn normalize_lexical_under_root(
    path: &std::path::Path,
    canon_root: &std::path::Path,
) -> Option<PathBuf> {
    let mut stack: Vec<std::ffi::OsString> = Vec::new();
    for comp in path.components() {
        match comp {
            std::path::Component::RootDir => {
                stack.clear();
            }
            std::path::Component::Prefix(p) => {
                stack.clear();
                stack.push(p.as_os_str().to_os_string());
            }
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                stack.pop();
            }
            std::path::Component::Normal(s) => stack.push(s.to_os_string()),
        }
    }
    let mut abs = PathBuf::from("/");
    for seg in stack {
        abs.push(seg);
    }
    abs.strip_prefix(canon_root).ok().map(PathBuf::from)
}

fn feed_str_dict(h: &mut blake3::Hasher, entries: &[crate::proto::StringDictEntry]) {
    let mut sorted: Vec<(&str, &str)> = entries
        .iter()
        .map(|e| (e.key.as_deref().unwrap_or(""), e.value.as_deref().unwrap_or("")))
        .collect();
    sorted.sort_unstable();
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (k, v) in sorted {
        feed_str(h, k);
        feed_str(h, v);
    }
}

fn feed_label_dict_unary(h: &mut blake3::Hasher, entries: &[crate::proto::LabelDictUnaryEntry]) {
    let mut sorted: Vec<(&str, &str)> = entries
        .iter()
        .map(|e| (e.key.as_deref().unwrap_or(""), e.value.as_deref().unwrap_or("")))
        .collect();
    sorted.sort_unstable();
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (k, v) in sorted {
        feed_str(h, k);
        feed_str(h, v);
    }
}

fn feed_label_keyed_str_dict(
    h: &mut blake3::Hasher,
    entries: &[crate::proto::LabelKeyedStringDictEntry],
) {
    let mut sorted: Vec<(&str, &str)> = entries
        .iter()
        .map(|e| (e.key.as_deref().unwrap_or(""), e.value.as_deref().unwrap_or("")))
        .collect();
    sorted.sort_unstable();
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (k, v) in sorted {
        feed_str(h, k);
        feed_str(h, v);
    }
}

fn feed_label_list_dict(h: &mut blake3::Hasher, entries: &[crate::proto::LabelListDictEntry]) {
    let mut sorted: Vec<(&str, &[String])> = entries
        .iter()
        .map(|e| (e.key.as_deref().unwrap_or(""), e.value.as_slice()))
        .collect();
    sorted.sort_unstable_by_key(|&(k, _)| k);
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (k, vals) in sorted {
        feed_str(h, k);
        h.update(&(vals.len() as u64).to_le_bytes());
        for v in vals {
            feed_str(h, v);
        }
    }
}

fn feed_str_list_dict(h: &mut blake3::Hasher, entries: &[crate::proto::StringListDictEntry]) {
    let mut sorted: Vec<(&str, &[String])> = entries
        .iter()
        .map(|e| (e.key.as_deref().unwrap_or(""), e.value.as_slice()))
        .collect();
    sorted.sort_unstable_by_key(|&(k, _)| k);
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (k, vals) in sorted {
        feed_str(h, k);
        h.update(&(vals.len() as u64).to_le_bytes());
        for v in vals {
            feed_str(h, v);
        }
    }
}

fn feed_license(h: &mut blake3::Hasher, lic: &crate::proto::License) {
    h.update(&(lic.license_type.len() as u64).to_le_bytes());
    for s in &lic.license_type {
        feed_str(h, s);
    }
    h.update(&(lic.exception.len() as u64).to_le_bytes());
    for s in &lic.exception {
        feed_str(h, s);
    }
}

fn feed_fileset(h: &mut blake3::Hasher, fs: &[crate::proto::FilesetEntry]) {
    h.update(&(fs.len() as u64).to_le_bytes());
    for e in fs {
        feed_str(h, e.source.as_deref().unwrap_or(""));
        feed_str(h, e.destination_directory.as_deref().unwrap_or(""));
        h.update(&[e.files_present.map_or(2, u8::from)]);
        h.update(&(e.file.len() as u64).to_le_bytes());
        for f in &e.file {
            feed_str(h, f);
        }
        h.update(&(e.exclude.len() as u64).to_le_bytes());
        for x in &e.exclude {
            feed_str(h, x);
        }
        h.update(&e.symlink_behavior.unwrap_or(-1).to_le_bytes());
        feed_str(h, e.strip_prefix.as_deref().unwrap_or(""));
    }
}

/// Computes a deterministic, injective, length-framed BLAKE3 hash of a rule's intrinsic definition
/// (rule class, Starlark rule environment hash, sorted attributes, selector lists, outputs, and defaults).
fn hash_rule_intrinsic(rule: &Rule) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"RULE\0");
    feed_str(&mut hasher, rule.rule_class.as_deref().unwrap_or(""));
    // R4-#3: Fold Bazel's `skylark_environment_hash_code` (field 12) when present so Starlark
    // rule `_impl` changes always invalidate the rule even if `BUILD.bazel` omits `subinclude`.
    if let Some(env_hash) = rule.skylark_environment_hash_code.as_deref() {
        hasher.update(&[1u8]);
        feed_str(&mut hasher, env_hash);
    } else {
        hasher.update(&[0u8]);
    }

    // Sort attributes by name for determinism across Bazel query runs.
    let mut attrs: Vec<&Attribute> = rule.attribute.iter().collect();
    attrs.sort_unstable_by_key(|a| a.name.as_deref().unwrap_or(""));
    let filtered_count = attrs
        .iter()
        .filter(|a| a.name.as_deref().unwrap_or("") != "generator_location")
        .count();
    hasher.update(&(filtered_count as u64).to_le_bytes());

    for attr in attrs {
        let attr_name = attr.name.as_deref().unwrap_or("");
        // `generator_location` embeds BUILD line/column numbers; edits to comments/blank lines
        // shift it without changing build semantics.
        if attr_name == "generator_location" {
            continue;
        }
        feed_str(&mut hasher, attr_name);
        hasher.update(&attr.r#type.unwrap_or(-1).to_le_bytes());
        hasher.update(&[attr.nodep.map_or(2, u8::from)]);

        if let Some(v) = attr.int_value {
            hasher.update(&[1u8]);
            hasher.update(&v.to_le_bytes());
        } else {
            hasher.update(&[0u8]);
        }
        if let Some(v) = attr.boolean_value {
            hasher.update(&[1u8, u8::from(v)]);
        } else {
            hasher.update(&[0u8]);
        }
        if let Some(v) = attr.tristate_value {
            hasher.update(&[1u8]);
            hasher.update(&v.to_le_bytes());
        } else {
            hasher.update(&[0u8]);
        }
        if let Some(s) = attr.string_value.as_deref() {
            hasher.update(&[1u8]);
            feed_str(&mut hasher, s);
        } else {
            hasher.update(&[0u8]);
        }

        hasher.update(&(attr.string_list_value.len() as u64).to_le_bytes());
        for s in &attr.string_list_value {
            feed_str(&mut hasher, s);
        }
        hasher.update(&(attr.int_list_value.len() as u64).to_le_bytes());
        for v in &attr.int_list_value {
            hasher.update(&v.to_le_bytes());
        }
        feed_str_dict(&mut hasher, &attr.string_dict_value);
        feed_label_dict_unary(&mut hasher, &attr.label_dict_unary_value);
        feed_label_keyed_str_dict(&mut hasher, &attr.label_keyed_string_dict_value);
        feed_label_list_dict(&mut hasher, &attr.label_list_dict_value);
        feed_str_list_dict(&mut hasher, &attr.string_list_dict_value);
        if let Some(lic) = &attr.license {
            hasher.update(&[1u8]);
            feed_license(&mut hasher, lic);
        } else {
            hasher.update(&[0u8]);
        }
        feed_fileset(&mut hasher, &attr.fileset_list_value);

        if let Some(sel_list) = &attr.selector_list {
            hasher.update(&[1u8]);
            hasher.update(&sel_list.r#type.unwrap_or(-1).to_le_bytes());
            hasher.update(&(sel_list.elements.len() as u64).to_le_bytes());
            for sel in &sel_list.elements {
                hasher.update(&[sel.has_default_value.map_or(2, u8::from)]);
                feed_str(&mut hasher, sel.no_match_error.as_deref().unwrap_or(""));
                hasher.update(&(sel.entries.len() as u64).to_le_bytes());
                for entry in &sel.entries {
                    feed_str(&mut hasher, entry.label.as_deref().unwrap_or(""));
                    hasher.update(&[entry.is_default_value.map_or(2, u8::from)]);
                    if let Some(v) = entry.int_value {
                        hasher.update(&[1u8]);
                        hasher.update(&v.to_le_bytes());
                    } else {
                        hasher.update(&[0u8]);
                    }
                    if let Some(v) = entry.boolean_value {
                        hasher.update(&[1u8, u8::from(v)]);
                    } else {
                        hasher.update(&[0u8]);
                    }
                    if let Some(v) = entry.tristate_value {
                        hasher.update(&[1u8]);
                        hasher.update(&v.to_le_bytes());
                    } else {
                        hasher.update(&[0u8]);
                    }
                    if let Some(s) = entry.string_value.as_deref() {
                        hasher.update(&[1u8]);
                        feed_str(&mut hasher, s);
                    } else {
                        hasher.update(&[0u8]);
                    }
                    hasher.update(&(entry.string_list_value.len() as u64).to_le_bytes());
                    for s in &entry.string_list_value {
                        feed_str(&mut hasher, s);
                    }
                    hasher.update(&(entry.int_list_value.len() as u64).to_le_bytes());
                    for v in &entry.int_list_value {
                        hasher.update(&v.to_le_bytes());
                    }
                    feed_str_dict(&mut hasher, &entry.string_dict_value);
                    feed_label_dict_unary(&mut hasher, &entry.label_dict_unary_value);
                    feed_label_keyed_str_dict(&mut hasher, &entry.label_keyed_string_dict_value);
                    feed_label_list_dict(&mut hasher, &entry.label_list_dict_value);
                    feed_str_list_dict(&mut hasher, &entry.string_list_dict_value);
                    if let Some(lic) = &entry.license {
                        hasher.update(&[1u8]);
                        feed_license(&mut hasher, lic);
                    } else {
                        hasher.update(&[0u8]);
                    }
                    feed_fileset(&mut hasher, &entry.fileset_list_value);
                }
            }
        } else {
            hasher.update(&[0u8]);
        }
    }

    let mut outputs = rule.rule_output.clone();
    outputs.sort();
    hasher.update(&(outputs.len() as u64).to_le_bytes());
    for out in &outputs {
        feed_str(&mut hasher, out);
    }

    let mut default_settings = rule.default_setting.clone();
    default_settings.sort();
    hasher.update(&(default_settings.len() as u64).to_le_bytes());
    for ds in &default_settings {
        feed_str(&mut hasher, ds);
    }

    *hasher.finalize().as_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::SourceFile;

    #[test]
    fn builds_graph_rdeps_and_levels() {
        let mut g = BuildGraph::with_capacity(8);
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some("//a:a.rs".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//a:lib".into()),
                    rule_class: Some("rust_library".into()),
                    rule_input: vec!["//a:a.rs".into()],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//b:bin".into()),
                    rule_class: Some("rust_binary".into()),
                    rule_input: vec!["//a:lib".into()],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.build_reverse_edges();

        let src = g.node_by_label("//a:a.rs").unwrap();
        let rdeps = g.reverse_deps(&[src]);
        assert_eq!(rdeps.len(), 3);

        let levels = g.topological_scc_levels();
        assert_eq!(levels.len(), 3);
    }

    #[test]
    fn link_build_subincludes_propagates_bzl_without_linking_build_file() {
        let mut g = BuildGraph::with_capacity(8);
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some("//rbe:defs.bzl".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some("//pkg:BUILD.bazel".into()),
                    subinclude: vec!["//rbe:defs.bzl".into()],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//pkg:lib".into()),
                    rule_class: Some("rust_library".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//other:lib".into()),
                    rule_class: Some("rust_library".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.link_build_subincludes(None);
        g.build_reverse_edges();

        let bzl = g.node_by_label("//rbe:defs.bzl").unwrap();
        let pkg_lib = g.node_by_label("//pkg:lib").unwrap();
        let other_lib = g.node_by_label("//other:lib").unwrap();
        let build_file = g.node_by_label("//pkg:BUILD.bazel").unwrap();

        let bzl_rdeps = g.reverse_deps(&[bzl]);
        assert!(bzl_rdeps.contains(&pkg_lib));
        assert!(!bzl_rdeps.contains(&other_lib));

        // Editing BUILD.bazel itself must NOT create an edge to untouched rules in //pkg.
        let build_rdeps = g.reverse_deps(&[build_file]);
        assert!(!build_rdeps.contains(&pkg_lib));
    }

    #[test]
    fn expand_suites_collects_nested_manual_members_without_suites() {
        let mut g = BuildGraph::with_capacity(8);
        for (name, rc, deps, tags) in [
            ("//rbe:verify_matrix", "test_suite", vec!["//rbe/verify:all_matrix"], vec!["manual"]),
            (
                "//rbe/verify:all_matrix",
                "test_suite",
                vec!["//rbe/verify:win_a", "//rbe/verify:lockstep_a"],
                vec!["manual"],
            ),
            ("//rbe/verify:win_a", "windows_rbe_test", vec![], vec!["manual", "windows"]),
            ("//rbe/verify:lockstep_a", "linux_lockstep_test", vec![], vec!["manual", "lockstep"]),
            ("//site:manual_only", "sh_test", vec![], vec!["manual"]),
        ] {
            g.ingest_target(
                Target {
                    r#type: Some(target_type::RULE),
                    rule: Some(Rule {
                        name: Some(name.into()),
                        rule_class: Some(rc.into()),
                        rule_input: deps.into_iter().map(str::to_string).collect(),
                        attribute: vec![Attribute {
                            name: Some("tags".into()),
                            string_list_value: tags.into_iter().map(str::to_string).collect(),
                            ..Default::default()
                        }],
                        ..Default::default()
                    }),
                    ..Default::default()
                },
                None,
            );
        }
        g.build_reverse_edges();

        let members = g.expand_suites(&["//rbe:verify_matrix".to_string()]);
        let labels: Vec<&str> = members.iter().map(|&id| g.label_of(id)).collect();
        assert_eq!(labels.len(), 2);
        assert!(labels.contains(&"//rbe/verify:win_a"));
        assert!(labels.contains(&"//rbe/verify:lockstep_a"));
    }
}
