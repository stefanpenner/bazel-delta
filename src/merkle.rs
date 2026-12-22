#![forbid(unsafe_code)]
//! Pure Injective Merkle-DAG / SCC Hashing, Verified Snapshot Merge-Diff, and
//! Bounds-Checked CSR / Reverse-BFS Primitives (`bazel-delta` Crypto & Graph Kernel).
//!
//! Zero I/O, zero `unsafe`, `rustfmt`-clean (~200 code LOC).
//! Encoding injectivity (`encode(a) = encode(b) => a = b`) is machine-checked in
//! `spec/MerkleDag.lean`.

use std::cmp::Ordering;
use std::collections::VecDeque;

use crate::wire::TcbError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeContentDigest {
    None,
    SourceFile([u8; 32]),
    ExternalRepo([u8; 32]),
}

pub struct SccMemberInput<'a> {
    pub label: &'a str,
    pub intrinsic_hash: &'a [u8; 32],
    pub content: NodeContentDigest,
    pub internal_dep_labels: &'a [&'a str],
    pub external_deps: &'a [(&'a str, [u8; 32])],
}

#[inline]
fn feed_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

#[inline]
fn feed_content(h: &mut blake3::Hasher, c: NodeContentDigest) {
    match c {
        NodeContentDigest::None => {
            h.update(&[0u8]);
        }
        NodeContentDigest::SourceFile(d) => {
            h.update(&[1u8]);
            h.update(&d);
        }
        NodeContentDigest::ExternalRepo(d) => {
            h.update(&[2u8]);
            h.update(&d);
        }
    }
}

/// Injective, domain-separated, length-framed Merkle-DAG node hash sorting `dep_hashes` in place
/// (zero extra allocation on the hot path).
#[inline]
pub fn hash_merkle_node_mut(
    label: &str,
    seed_digest: &[u8; 32],
    bzlmod_global_digest: &[u8; 32],
    intrinsic_hash: &[u8; 32],
    content: NodeContentDigest,
    dep_hashes: &mut [[u8; 32]],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"NODE\0");
    feed_str(&mut h, label);
    h.update(seed_digest);
    h.update(bzlmod_global_digest);
    h.update(intrinsic_hash);
    feed_content(&mut h, content);
    h.update(&(dep_hashes.len() as u64).to_le_bytes());
    if dep_hashes.len() > 1 {
        dep_hashes.sort_unstable();
    }
    for dh in dep_hashes.iter() {
        h.update(dh);
    }
    *h.finalize().as_bytes()
}

/// Immutable wrapper over `hash_merkle_node_mut` (stack-buffered for <= 8 deps).
#[inline]
pub fn hash_merkle_node(
    label: &str,
    seed_digest: &[u8; 32],
    bzlmod_global_digest: &[u8; 32],
    intrinsic_hash: &[u8; 32],
    content: NodeContentDigest,
    dep_hashes: &[[u8; 32]],
) -> [u8; 32] {
    if dep_hashes.len() <= 8 {
        let mut small = [[0u8; 32]; 8];
        let slice = &mut small[..dep_hashes.len()];
        slice.copy_from_slice(dep_hashes);
        hash_merkle_node_mut(
            label,
            seed_digest,
            bzlmod_global_digest,
            intrinsic_hash,
            content,
            slice,
        )
    } else {
        let mut owned = dep_hashes.to_vec();
        hash_merkle_node_mut(
            label,
            seed_digest,
            bzlmod_global_digest,
            intrinsic_hash,
            content,
            &mut owned,
        )
    }
}

/// Injective SCC cycle hash encoding every member's full internal AND external adjacency.
pub fn hash_merkle_scc<'a>(
    seed_digest: &[u8; 32],
    bzlmod_global_digest: &[u8; 32],
    members: &[SccMemberInput<'a>],
) -> Vec<(&'a str, [u8; 32])> {
    let mut order: Vec<usize> = (0..members.len()).collect();
    order.sort_unstable_by(|&a, &b| members[a].label.cmp(members[b].label));
    let mut h = blake3::Hasher::new();
    h.update(b"SCC\0");
    h.update(seed_digest);
    h.update(bzlmod_global_digest);
    h.update(&(order.len() as u64).to_le_bytes());
    for &idx in &order {
        let m = &members[idx];
        feed_str(&mut h, m.label);
        h.update(m.intrinsic_hash);
        feed_content(&mut h, m.content);
        let mut int_deps = m.internal_dep_labels.to_vec();
        int_deps.sort_unstable();
        h.update(&(int_deps.len() as u64).to_le_bytes());
        for d in int_deps {
            feed_str(&mut h, d);
        }
        let mut ext_deps = m.external_deps.to_vec();
        ext_deps.sort_unstable();
        h.update(&(ext_deps.len() as u64).to_le_bytes());
        for (dl, dh) in ext_deps {
            feed_str(&mut h, dl);
            h.update(&dh);
        }
    }
    let scc_digest = *h.finalize().as_bytes();
    order
        .into_iter()
        .map(|idx| {
            let lbl = members[idx].label;
            let mut mh = blake3::Hasher::new();
            mh.update(b"SCC_MEMBER\0");
            mh.update(&scc_digest);
            feed_str(&mut mh, lbl);
            (lbl, *mh.finalize().as_bytes())
        })
        .collect()
}

/// Validates strict ascending unique label order across the entire input sequence.
pub fn validate_sorted_labels<'a, I: IntoIterator<Item = &'a str>>(
    labels: I,
) -> Result<(), TcbError> {
    let mut prev: Option<&'a str> = None;
    for (index, label) in labels.into_iter().enumerate() {
        if prev.is_some_and(|p| label <= p) {
            return Err(TcbError::UnsortedOrDuplicateLabel {
                index,
                label: label.to_string(),
            });
        }
        prev = Some(label);
    }
    Ok(())
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SnapshotDiff {
    pub added: Vec<String>,
    pub modified: Vec<String>,
    pub removed: Vec<String>,
}

/// Validated O(N + M) sorted-merge diff over strictly sorted unique-label inputs.
pub fn diff_sorted_entries<T>(
    base: &[T],
    head: &[T],
    label_of: impl Fn(&T) -> &str,
    hash_of: impl Fn(&T) -> &[u8; 32],
    matches_filter: impl Fn(&T) -> bool,
) -> Result<SnapshotDiff, TcbError> {
    validate_sorted_labels(base.iter().map(&label_of))?;
    validate_sorted_labels(head.iter().map(&label_of))?;
    let (mut out, mut i, mut j) = (SnapshotDiff::default(), 0usize, 0usize);
    while i < base.len() && j < head.len() {
        match label_of(&base[i]).cmp(label_of(&head[j])) {
            Ordering::Less => {
                if matches_filter(&base[i]) {
                    out.removed.push(label_of(&base[i]).into());
                }
                i += 1;
            }
            Ordering::Greater => {
                if matches_filter(&head[j]) {
                    out.added.push(label_of(&head[j]).into());
                }
                j += 1;
            }
            Ordering::Equal => {
                if hash_of(&base[i]) != hash_of(&head[j]) && matches_filter(&head[j]) {
                    out.modified.push(label_of(&head[j]).into());
                }
                i += 1;
                j += 1;
            }
        }
    }
    out.removed.extend(
        base[i..]
            .iter()
            .filter(|e| matches_filter(e))
            .map(|e| label_of(e).into()),
    );
    out.added.extend(
        head[j..]
            .iter()
            .filter(|e| matches_filter(e))
            .map(|e| label_of(e).into()),
    );
    Ok(out)
}

pub fn validate_csr(
    name: &'static str,
    offsets: &[u32],
    edges: &[u32],
    expected_rows: usize,
    max_edge_val: usize,
) -> Result<(), TcbError> {
    let err = |detail: String| Err(TcbError::InvalidCsr { name, detail });
    if offsets.len() != expected_rows + 1 {
        return err(format!(
            "offsets len {} != {}",
            offsets.len(),
            expected_rows + 1
        ));
    }
    if offsets[0] != 0 {
        return err(format!("offsets[0] == {} != 0", offsets[0]));
    }
    if let Some(w) = offsets.windows(2).find(|w| w[1] < w[0]) {
        return err(format!("non-monotone {} > {}", w[0], w[1]));
    }
    if (*offsets.last().unwrap_or(&0) as usize) != edges.len() {
        return err("final offset != edges.len()".into());
    }
    if let Some(&bad) = edges.iter().find(|&&e| (e as usize) >= max_edge_val) {
        return err(format!("edge {bad} >= {max_edge_val}"));
    }
    Ok(())
}

#[inline]
pub fn csr_neighbors<'a>(offsets: &'a [u32], edges: &'a [u32], node: usize) -> &'a [u32] {
    if node.checked_add(1).is_none_or(|n1| n1 >= offsets.len()) {
        return &[];
    }
    let (s, e) = (offsets[node] as usize, offsets[node + 1] as usize);
    if s <= e && e <= edges.len() {
        &edges[s..e]
    } else {
        &[]
    }
}

pub fn reverse_bfs_graph(
    rdeps_offsets: &[u32],
    rdeps_edges: &[u32],
    num_nodes: usize,
    seeds: &[u32],
) -> Result<Vec<u32>, TcbError> {
    validate_csr("rdeps", rdeps_offsets, rdeps_edges, num_nodes, num_nodes)?;
    let mut visited = vec![false; num_nodes];
    let mut q = VecDeque::with_capacity(seeds.len() * 2);
    let mut out = Vec::with_capacity(seeds.len() * 2);
    for &seed in seeds {
        if (seed as usize) >= num_nodes {
            return Err(TcbError::SeedOutOfBounds { seed, num_nodes });
        }
        if !visited[seed as usize] {
            visited[seed as usize] = true;
            q.push_back(seed);
        }
    }
    while let Some(u) = q.pop_front() {
        out.push(u);
        for &v in csr_neighbors(rdeps_offsets, rdeps_edges, u as usize) {
            if (v as usize) < num_nodes && !visited[v as usize] {
                visited[v as usize] = true;
                q.push_back(v);
            }
        }
    }
    Ok(out)
}
