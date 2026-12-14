//! Parallel BLAKE3 file hasher and topological Merkle-DAG target hasher.

use std::fs::File;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

use rayon::prelude::*;

use crate::bzlmod::BzlmodDigests;
use crate::cache::{FileHashCache, FileStatKey};
use crate::graph::{BuildGraph, NodeId, TargetKind};
use crate::label::parse_label;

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
/// - Symlinks: hashes link target path (handles dangling symlinks).
/// - Directories: recursively hashes sorted `(name, child_digest)` entries.
pub fn hash_file(path: &Path) -> io::Result<[u8; 32]> {
    let meta = std::fs::symlink_metadata(path)?;
    let ft = meta.file_type();

    if ft.is_symlink() {
        let target = std::fs::read_link(path)?;
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"SYMLINK\0");
        let target_str = target.to_string_lossy();
        hasher.update(&(target_str.len() as u64).to_le_bytes());
        hasher.update(target_str.as_bytes());
        // Also hash referent bytes if the symlink resolves to an existing regular file.
        if let Ok(resolved_meta) = std::fs::metadata(path) {
            if resolved_meta.is_file() {
                if let Ok(mut file) = File::open(path) {
                    hasher.update(&[1u8]);
                    let mut buf = [0u8; 64 * 1024];
                    loop {
                        let n = file.read(&mut buf)?;
                        if n == 0 {
                            break;
                        }
                        hasher.update(&buf[..n]);
                    }
                }
            }
        }
        return Ok(*hasher.finalize().as_bytes());
    }

    if ft.is_dir() {
        let mut entries: Vec<(String, PathBuf)> = Vec::new();
        for entry in std::fs::read_dir(path)? {
            let entry = entry?;
            entries.push((
                entry.file_name().to_string_lossy().into_owned(),
                entry.path(),
            ));
        }
        entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));

        let mut hasher = blake3::Hasher::new();
        hasher.update(b"DIR\0");
        for (name, child_path) in entries {
            let child_hash = hash_file(&child_path)?;
            hasher.update(name.as_bytes());
            hasher.update(b"\0");
            hasher.update(&child_hash);
        }
        return Ok(*hasher.finalize().as_bytes());
    }

    #[cfg(unix)]
    let exec_bit = u8::from(
        (std::os::unix::fs::PermissionsExt::mode(&meta.permissions()) & 0o100) != 0,
    );
    #[cfg(not(unix))]
    let exec_bit = 0u8;

    let mut file = File::open(path)?;
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"FILE\0");
    hasher.update(&[exec_bit]);
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(*hasher.finalize().as_bytes())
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
        hasher.update(rel_or_abs.to_string_lossy().as_bytes());
        hasher.update(b"\0");
        match hash_file(&full) {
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
                        for (id, h) in
                            hash_scc_cycle(graph, scc, &seed_digest, &file_hashes, &node_hashes)
                        {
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
                                hash_scc_cycle(graph, scc, &seed_digest, &file_hashes, &node_hashes)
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

// do not pretty — hot kernel: reuses caller scratch Vec for zero per-node heap allocs.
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
    let mut hasher = blake3::Hasher::new();
    hasher.update(seed_digest);
    hasher.update(&node.intrinsic_hash);

    if let Some(fh) = file_hashes[id.0 as usize] {
        hasher.update(&[1u8]);
        hasher.update(&fh);
    } else if !bzlmod.repo_digests.is_empty() {
        if let Some(parsed) = parse_label(graph.label_of(id)) {
            if !parsed.is_main_repo() {
                if let Some(repo_digest) = bzlmod.digest_for_repo(parsed.repo) {
                    hasher.update(&[2u8]);
                    hasher.update(&repo_digest);
                } else {
                    hasher.update(&[0u8]);
                }
            } else {
                hasher.update(&[0u8]);
            }
        } else {
            hasher.update(&[0u8]);
        }
    } else {
        hasher.update(&[0u8]);
    }

    let dep_len = node.deps.len();
    if dep_len == 1 {
        hasher.update(&node_hashes[node.deps[0].0 as usize]);
    } else if dep_len > 1 && dep_len <= 8 {
        let mut small = [[0u8; 32]; 8];
        for (i, &d) in node.deps.iter().enumerate() {
            small[i] = node_hashes[d.0 as usize];
        }
        small[..dep_len].sort_unstable();
        for dh in &small[..dep_len] {
            hasher.update(dh);
        }
    } else if dep_len > 8 {
        scratch.clear();
        for &d in &node.deps {
            scratch.push(node_hashes[d.0 as usize]);
        }
        scratch.sort_unstable();
        for dh in scratch.iter() {
            hasher.update(dh);
        }
    }

    *hasher.finalize().as_bytes()
}

fn hash_scc_cycle(
    graph: &BuildGraph,
    scc: &[NodeId],
    seed_digest: &[u8; 32],
    file_hashes: &[Option<[u8; 32]>],
    node_hashes: &[[u8; 32]],
) -> Vec<(NodeId, [u8; 32])> {
    let mut members: Vec<NodeId> = scc.to_vec();
    members.sort_unstable_by(|&a, &b| graph.label_of(a).cmp(graph.label_of(b)));

    let mut scc_hasher = blake3::Hasher::new();
    scc_hasher.update(b"SCC\0");
    scc_hasher.update(seed_digest);

    let mut ext_dep_hashes: Vec<[u8; 32]> = Vec::new();
    for &id in &members {
        let node = &graph.nodes[id.0 as usize];
        scc_hasher.update(graph.label_of(id).as_bytes());
        scc_hasher.update(&node.intrinsic_hash);
        if let Some(fh) = file_hashes[id.0 as usize] {
            scc_hasher.update(&[1u8]);
            scc_hasher.update(&fh);
        } else {
            scc_hasher.update(&[0u8]);
        }
        for &dep in &node.deps {
            if !members.contains(&dep) {
                ext_dep_hashes.push(node_hashes[dep.0 as usize]);
            }
        }
    }
    ext_dep_hashes.sort_unstable();
    ext_dep_hashes.dedup();
    for dh in &ext_dep_hashes {
        scc_hasher.update(dh);
    }

    let scc_digest = *scc_hasher.finalize().as_bytes();
    members
        .into_iter()
        .map(|id| {
            let mut h = blake3::Hasher::new();
            h.update(&scc_digest);
            h.update(graph.label_of(id).as_bytes());
            (id, *h.finalize().as_bytes())
        })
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
