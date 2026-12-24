//! Parallel BLAKE3 file hasher and topological Merkle-DAG target hasher.

use std::ffi::OsString;
use std::fs::File;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

use rayon::prelude::*;

use crate::bzlmod::BzlmodDigests;
use crate::cache::{FileHashCache, FileStatKey};
use crate::graph::{BuildGraph, NodeId, TargetKind};
use crate::label::parse_label;

impl FileHashCache {
    /// Hashes `path` with BLAKE3 via the stat cache (`BDLC` v3), bypassing symlinks/directories.
    pub fn hash_or_get(&self, path: &Path) -> io::Result<([u8; 32], Option<FileStatKey>, bool)> {
        self.hash_or_get_with(path, hash_file)
    }
}

/// Configuration for target hash computation.
#[derive(Debug, Clone, Default)]
pub struct HashConfig {
    /// Additional workspace files whose contents invalidate all targets when changed
    /// (e.g., `.bazelrc`, `.bazelversion`).
    pub seed_filepaths: Vec<PathBuf>,
    /// Optional workspace root used to resolve relative seed filepaths and `MODULE.bazel.lock`.
    pub workspace_root: Option<PathBuf>,
    /// Optional pre-parsed Bzlmod per-repo digests (auto-loaded from `workspace_root` if `None`).
    pub bzlmod_digests: Option<BzlmodDigests>,
    /// Optional path to persistent `(mtime, size, ino)` BLAKE3 file hash cache.
    pub cache_path: Option<PathBuf>,
}

/// Output of Merkle-DAG target hashing.
#[derive(Debug, Clone)]
pub struct GraphHashes {
    /// Transitive BLAKE3 hash for every node in `BuildGraph::nodes`, indexed by `NodeId.0`.
    pub node_hashes: Vec<[u8; 32]>,
    /// Combined digest of all configured seed files (all zeros if none).
    pub seed_digest: [u8; 32],
    /// Number of source files hashed from disk.
    pub files_hashed: usize,
    /// Number of source files served from the `(mtime, size, ino)` stat cache.
    pub files_cached: usize,
    /// Number of source files missing on disk (hashed by label/sentinel).
    pub files_missing: usize,
}

/// Hashes a file, symlink, or directory on disk using streaming BLAKE3.
/// - Regular files: mixes user-executable bit (`mode & 0o100`) + file contents.
/// - Symlinks: hashes link target path plus referent metadata/content (regular file + exec bit,
///   or recursive directory contents), propagating non-NotFound I/O errors cleanly.
/// - Directories: recursively hashes sorted `(name, child_digest)` entries.
pub fn hash_file(path: &Path) -> io::Result<[u8; 32]> {
    hash_file_bounded(path, 0)
}

const MAX_SYMLINK_DIR_DEPTH: usize = 64;

fn file_exec_bit(meta: &std::fs::Metadata) -> u8 {
    #[cfg(unix)]
    {
        u8::from((std::os::unix::fs::PermissionsExt::mode(&meta.permissions()) & 0o100) != 0)
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0u8
    }
}

#[inline(never)]
fn hash_dir_entries_digest(entries: &[(OsString, [u8; 32])]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"DIR\0");
    hasher.update(&(entries.len() as u64).to_le_bytes());
    for (name, child_hash) in entries {
        let name = name.as_encoded_bytes();
        hasher.update(&(name.len() as u64).to_le_bytes());
        hasher.update(name);
        hasher.update(child_hash);
    }
    *hasher.finalize().as_bytes()
}

fn hash_dir_contents(path: &Path, depth: usize) -> io::Result<[u8; 32]> {
    if depth > MAX_SYMLINK_DIR_DEPTH {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "directory/symlink nesting exceeded {MAX_SYMLINK_DIR_DEPTH}: {}",
                path.display()
            ),
        ));
    }
    let mut entries: Vec<(OsString, PathBuf)> = Vec::new();
    for entry in std::fs::read_dir(path)? {
        let entry = entry?;
        entries.push((entry.file_name(), entry.path()));
    }
    entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));

    let mut hashed_entries: Vec<(OsString, [u8; 32])> = Vec::with_capacity(entries.len());
    for (name, child_path) in entries {
        let child_hash = hash_file_bounded(&child_path, depth + 1)?;
        hashed_entries.push((name, child_hash));
    }
    Ok(hash_dir_entries_digest(&hashed_entries))
}

#[inline(never)]
fn hash_file_stream(path: &Path, hasher: &mut blake3::Hasher) -> io::Result<()> {
    let mut file = File::open(path)?;
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(())
}

#[inline(never)]
fn hash_regular_file(path: &Path, exec_bit: u8) -> io::Result<[u8; 32]> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"FILE\0");
    hasher.update(&[exec_bit]);
    hash_file_stream(path, &mut hasher)?;
    Ok(*hasher.finalize().as_bytes())
}

enum SymlinkReferent<'a> {
    Dangling,
    File { path: &'a Path, exec_bit: u8 },
    Dir([u8; 32]),
    Other,
}

#[inline(never)]
fn hash_symlink_leaf(target: &Path, referent: SymlinkReferent<'_>) -> io::Result<[u8; 32]> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"SYMLINK\0");
    let target = target.as_os_str().as_encoded_bytes();
    hasher.update(&(target.len() as u64).to_le_bytes());
    hasher.update(target);
    match referent {
        SymlinkReferent::Dangling => {
            hasher.update(&[0u8]);
        }
        SymlinkReferent::File { path, exec_bit } => {
            hasher.update(&[1u8, exec_bit]);
            hash_file_stream(path, &mut hasher)?;
        }
        SymlinkReferent::Dir(dir_hash) => {
            hasher.update(&[2u8]);
            hasher.update(&dir_hash);
        }
        SymlinkReferent::Other => {
            hasher.update(&[3u8]);
        }
    }
    Ok(*hasher.finalize().as_bytes())
}

fn hash_file_bounded(path: &Path, depth: usize) -> io::Result<[u8; 32]> {
    let meta = std::fs::symlink_metadata(path)?;
    let ft = meta.file_type();

    if ft.is_symlink() {
        let target = std::fs::read_link(path)?;
        let referent = match std::fs::metadata(path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => SymlinkReferent::Dangling,
            Err(e) => return Err(e),
            Ok(resolved_meta) if resolved_meta.is_file() => SymlinkReferent::File {
                path,
                exec_bit: file_exec_bit(&resolved_meta),
            },
            Ok(resolved_meta) if resolved_meta.is_dir() => {
                SymlinkReferent::Dir(hash_dir_contents(path, depth + 1)?)
            }
            Ok(_) => SymlinkReferent::Other,
        };
        return hash_symlink_leaf(&target, referent);
    }

    if ft.is_dir() {
        return hash_dir_contents(path, depth);
    }

    hash_regular_file(path, file_exec_bit(&meta))
}

/// Digests a seed directory: a local external repo. Skips `.git` and the `bazel-*` links of a
/// standalone build, and never follows a directory link, because those lead to an output tree.
fn hash_seed_dir(dir: &Path) -> io::Result<[u8; 32]> {
    let mut entries: Vec<(OsString, std::fs::FileType)> = std::fs::read_dir(dir)?
        .map(|e| e.and_then(|e| Ok((e.file_name(), e.file_type()?))))
        .collect::<io::Result<_>>()?;
    entries.retain(|(name, ft)| {
        name != ".git" && !(ft.is_symlink() && name.as_encoded_bytes().starts_with(b"bazel-"))
    });
    entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let hashed: Vec<(OsString, [u8; 32])> = entries
        .into_par_iter()
        .map(|(name, ft)| {
            let path = dir.join(&name);
            let digest = if ft.is_dir() {
                hash_seed_dir(&path)?
            } else if ft.is_symlink() && path.is_dir() {
                hash_symlink_leaf(&std::fs::read_link(&path)?, SymlinkReferent::Other)?
            } else {
                hash_file(&path)?
            };
            Ok((name, digest))
        })
        .collect::<io::Result<_>>()?;
    Ok(hash_dir_entries_digest(&hashed))
}

/// Computes the combined BLAKE3 digest of all seed files (sorted by path for determinism).
pub fn compute_seed_digest(
    seed_filepaths: &[PathBuf],
    workspace_root: Option<&Path>,
) -> io::Result<[u8; 32]> {
    if seed_filepaths.is_empty() {
        return Ok([0u8; 32]);
    }
    let mut sorted = seed_filepaths.to_vec();
    sorted.sort();
    sorted.dedup();

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"SEEDS\0");
    for rel_or_abs in &sorted {
        let full = if rel_or_abs.is_absolute() {
            rel_or_abs.clone()
        } else if let Some(root) = workspace_root {
            root.join(rel_or_abs)
        } else {
            rel_or_abs.clone()
        };
        hasher.update(rel_or_abs.as_os_str().as_encoded_bytes());
        hasher.update(b"\0");
        let digest = if full.is_dir() { hash_seed_dir(&full) } else { hash_file(&full) };
        match digest {
            Ok(digest) => {
                hasher.update(&[1u8]);
                hasher.update(&digest);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                hasher.update(&[0u8]);
            }
            Err(e) => return Err(e),
        }
    }
    Ok(*hasher.finalize().as_bytes())
}

/// Computes transitive Merkle-DAG BLAKE3 hashes for every target in `graph` in parallel.
pub fn compute_graph_hashes(graph: &BuildGraph, config: &HashConfig) -> io::Result<GraphHashes> {
    let n = graph.nodes.len();
    let seed_digest =
        compute_seed_digest(&config.seed_filepaths, config.workspace_root.as_deref())?;
    let bzlmod = config
        .bzlmod_digests
        .clone()
        .or_else(|| config.workspace_root.as_deref().map(BzlmodDigests::from_workspace))
        .unwrap_or_default();

    // Step 1: Parallel-hash all SourceFile nodes on disk (with optional stat cache).
    let mut cache = config
        .cache_path
        .as_deref()
        .map(FileHashCache::load)
        .unwrap_or_default();

    let source_entries: Vec<(usize, &Path)> = graph
        .nodes
        .iter()
        .enumerate()
        .filter_map(|(i, node)| {
            if node.kind == TargetKind::SourceFile {
                node.source_path.as_deref().map(|p| (i, p))
            } else {
                None
            }
        })
        .collect();

    let file_results: io::Result<Vec<(usize, Option<([u8; 32], Option<FileStatKey>, bool)>)>> =
        source_entries
            .par_iter()
            .map(|&(idx, path)| match cache.hash_or_get(path) {
                Ok(res) => Ok((idx, Some(res))),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Ok((idx, None)),
                Err(e) => Err(io::Error::new(
                    e.kind(),
                    format!("failed to hash source file `{}`: {e}", path.display()),
                )),
            })
            .collect();
    let file_results = file_results?;

    let mut file_hashes: Vec<Option<[u8; 32]>> = vec![None; n];
    let mut files_hashed = 0usize;
    let mut files_cached = 0usize;
    let mut files_missing = 0usize;
    let mut cache_dirty = false;
    for (idx, res) in file_results {
        match res {
            Some((h, key, hit)) => {
                if hit {
                    files_cached += 1;
                } else {
                    files_hashed += 1;
                    if let (Some(k), Some(p)) = (key, graph.nodes[idx].source_path.as_deref()) {
                        cache.insert(p, k, h);
                        cache_dirty = true;
                    }
                }
                file_hashes[idx] = Some(h);
            }
            None => {
                files_missing += 1;
            }
        }
    }
    if cache_dirty {
        if let Some(cp) = config.cache_path.as_deref() {
            cache.save(cp).map_err(|e| {
                io::Error::new(
                    e.kind(),
                    format!("failed to save stat cache `{}`: {e}", cp.display()),
                )
            })?;
        }
    }

    // Step 2: Topological level-by-level Merkle-DAG hashing.
    // do not pretty — hot kernel: Kahn's DAG fast-path eliminates N per-node SCC Vec allocs;
    // falls back to Tarjan SCC only if a cycle is detected. Serial in-place below 64 nodes
    // avoids Rayon barriers on deep chains; parallel with per-worker scratch Vec above 64.
    let mut node_hashes = vec![[0u8; 32]; n];
    let mut scratch: Vec<[u8; 32]> = Vec::with_capacity(32);
    let mut updates: Vec<(NodeId, [u8; 32])> = Vec::new();

    if let Some(dag_levels) = graph.topological_dag_levels() {
        for level in &dag_levels {
            if level.len() < 64 {
                for &id in level {
                    node_hashes[id.0 as usize] = hash_single_node(
                        graph,
                        id,
                        &seed_digest,
                        &bzlmod,
                        &file_hashes,
                        &node_hashes,
                        &mut scratch,
                    );
                }
            } else {
                level
                    .par_iter()
                    .map_init(
                        || Vec::<[u8; 32]>::with_capacity(32),
                        |worker_scratch, &id| {
                            let h = hash_single_node(
                                graph,
                                id,
                                &seed_digest,
                                &bzlmod,
                                &file_hashes,
                                &node_hashes,
                                worker_scratch,
                            );
                            (id, h)
                        },
                    )
                    .collect_into_vec(&mut updates);
                for &(id, h) in &updates {
                    node_hashes[id.0 as usize] = h;
                }
            }
        }
    } else {
        let levels = graph.topological_scc_levels();
        for level in &levels {
            if level.len() < 64 {
                for scc in level {
                    if scc.len() == 1 {
                        let id = scc[0];
                        node_hashes[id.0 as usize] = hash_single_node(
                            graph,
                            id,
                            &seed_digest,
                            &bzlmod,
                            &file_hashes,
                            &node_hashes,
                            &mut scratch,
                        );
                    } else {
                        for (id, h) in hash_scc_cycle(
                            graph,
                            scc,
                            &seed_digest,
                            &bzlmod,
                            &file_hashes,
                            &node_hashes,
                        ) {
                            node_hashes[id.0 as usize] = h;
                        }
                    }
                }
            } else {
                let updates: Vec<(NodeId, [u8; 32])> = level
                    .par_iter()
                    .map_init(
                        || Vec::<[u8; 32]>::with_capacity(32),
                        |worker_scratch, scc| {
                            if scc.len() == 1 {
                                let id = scc[0];
                                let h = hash_single_node(
                                    graph,
                                    id,
                                    &seed_digest,
                                    &bzlmod,
                                    &file_hashes,
                                    &node_hashes,
                                    worker_scratch,
                                );
                                vec![(id, h)]
                            } else {
                                hash_scc_cycle(
                                    graph,
                                    scc,
                                    &seed_digest,
                                    &bzlmod,
                                    &file_hashes,
                                    &node_hashes,
                                )
                            }
                        },
                    )
                    .flatten()
                    .collect();

                for (id, h) in updates {
                    node_hashes[id.0 as usize] = h;
                }
            }
        }
    }

    Ok(GraphHashes {
        node_hashes,
        seed_digest,
        files_hashed,
        files_cached,
        files_missing,
    })
}

#[inline]
fn resolve_content_digest(
    graph: &BuildGraph,
    id: NodeId,
    bzlmod: &BzlmodDigests,
    file_hashes: &[Option<[u8; 32]>],
) -> crate::tcb::NodeContentDigest {
    if let Some(fh) = file_hashes[id.0 as usize] {
        return crate::tcb::NodeContentDigest::SourceFile(fh);
    }
    if !bzlmod.repo_digests.is_empty()
        && let Some(parsed) = parse_label(graph.label_of(id))
        && !parsed.is_main_repo()
        && let Some(repo_digest) = bzlmod.digest_for_repo(parsed.repo)
    {
        return crate::tcb::NodeContentDigest::ExternalRepo(repo_digest);
    }
    crate::tcb::NodeContentDigest::None
}

// do not pretty — hot kernel: delegates to pure `tcb::hash_merkle_node`, reusing caller scratch for >8 deps.
#[inline]
fn hash_single_node(
    graph: &BuildGraph,
    id: NodeId,
    seed_digest: &[u8; 32],
    bzlmod: &BzlmodDigests,
    file_hashes: &[Option<[u8; 32]>],
    node_hashes: &[[u8; 32]],
    scratch: &mut Vec<[u8; 32]>,
) -> [u8; 32] {
    let node = &graph.nodes[id.0 as usize];
    let content = resolve_content_digest(graph, id, bzlmod, file_hashes);
    let label = graph.label_of(id);
    let dep_len = node.deps.len();
    if dep_len == 0 {
        crate::tcb::hash_merkle_node_mut(
            label,
            seed_digest,
            &bzlmod.global_digest,
            &node.intrinsic_hash,
            content,
            &mut [],
        )
    } else if dep_len <= 8 {
        let mut small = [[0u8; 32]; 8];
        for (i, &d) in node.deps.iter().enumerate() {
            small[i] = node_hashes[d.0 as usize];
        }
        crate::tcb::hash_merkle_node_mut(
            label,
            seed_digest,
            &bzlmod.global_digest,
            &node.intrinsic_hash,
            content,
            &mut small[..dep_len],
        )
    } else {
        scratch.clear();
        for &d in &node.deps {
            scratch.push(node_hashes[d.0 as usize]);
        }
        crate::tcb::hash_merkle_node_mut(
            label,
            seed_digest,
            &bzlmod.global_digest,
            &node.intrinsic_hash,
            content,
            scratch,
        )
    }
}

fn hash_scc_cycle(
    graph: &BuildGraph,
    scc: &[NodeId],
    seed_digest: &[u8; 32],
    bzlmod: &BzlmodDigests,
    file_hashes: &[Option<[u8; 32]>],
    node_hashes: &[[u8; 32]],
) -> Vec<(NodeId, [u8; 32])> {
    let mut members: Vec<NodeId> = scc.to_vec();
    members.sort_unstable_by(|&a, &b| graph.label_of(a).cmp(graph.label_of(b)));
    let member_set: rustc_hash::FxHashSet<NodeId> = members.iter().copied().collect();

    let mut int_lists: Vec<Vec<&str>> = Vec::with_capacity(members.len());
    let mut ext_lists: Vec<Vec<(&str, [u8; 32])>> = Vec::with_capacity(members.len());
    let mut contents = Vec::with_capacity(members.len());

    for &id in &members {
        let node = &graph.nodes[id.0 as usize];
        contents.push(resolve_content_digest(graph, id, bzlmod, file_hashes));
        let mut int_deps = Vec::new();
        let mut ext_deps = Vec::new();
        for &dep in &node.deps {
            if member_set.contains(&dep) {
                int_deps.push(graph.label_of(dep));
            } else {
                ext_deps.push((graph.label_of(dep), node_hashes[dep.0 as usize]));
            }
        }
        int_lists.push(int_deps);
        ext_lists.push(ext_deps);
    }

    let inputs: Vec<crate::tcb::SccMemberInput<'_>> = members
        .iter()
        .enumerate()
        .map(|(i, &id)| crate::tcb::SccMemberInput {
            label: graph.label_of(id),
            intrinsic_hash: &graph.nodes[id.0 as usize].intrinsic_hash,
            content: contents[i],
            internal_dep_labels: &int_lists[i],
            external_deps: &ext_lists[i],
        })
        .collect();

    let hashed = crate::tcb::hash_merkle_scc(seed_digest, &bzlmod.global_digest, &inputs);
    members
        .into_iter()
        .zip(hashed.into_iter().map(|(_, h)| h))
        .collect()
}

/// Encodes a 32-byte BLAKE3 hash as lowercase hex.
pub fn hex_encode(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decodes a 64-char hex string into `[u8; 32]`.
pub fn hex_decode(s: &str) -> Option<[u8; 32]> {
    if s.len() != 64 {
        return None;
    }
    let bytes = s.as_bytes();
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = hex_nibble(bytes[2 * i])?;
        let lo = hex_nibble(bytes[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

#[inline]
fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
