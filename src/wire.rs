#![forbid(unsafe_code)]
//! Pure binary wire primitives, validated CSR adjacency lists, IEEE CRC32, and TCB errors.
//!
//! Zero I/O, zero `unsafe`, shared by the pure TCB (`merkle`, `tcb`, `tgr1`) and codecs.

use anyhow::{Result, bail};
use thiserror::Error;

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum TcbError {
    #[error("invalid workspace-relative path: {0:?}")]
    InvalidPath(String),
    #[error("unsupported or unexpanded git change status: {0:?}")]
    UnsupportedGitStatus(Option<u8>),
    #[error("unsorted or duplicate label at index {index}: {label:?}")]
    UnsortedOrDuplicateLabel { index: usize, label: String },
    #[error("CSR `{name}` invalid: {detail}")]
    InvalidCsr { name: &'static str, detail: String },
    #[error("BFS seed {seed} out of bounds (num_nodes={num_nodes})")]
    SeedOutOfBounds { seed: u32, num_nodes: usize },
    #[error("conflicting mq-impact paths and file_changes: {0}")]
    ConflictingMqPaths(String),
    #[error("metadata-dependent filter applied to metadata-less JSON snapshot")]
    MissingSnapshotMetadata,
}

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
    pub fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn neighbors(&self, u: usize) -> &[u32] {
        csr_neighbors(&self.offsets, &self.edges, u)
    }

    pub fn validate(
        &self,
        name: &'static str,
        expected_rows: usize,
        max_edge_val: usize,
    ) -> Result<()> {
        validate_csr_raw(name, &self.offsets, &self.edges, expected_rows, max_edge_val)
            .map_err(anyhow::Error::from)
    }
}

pub fn validate_csr_raw(
    name: &'static str,
    offsets: &[u32],
    edges: &[u32],
    expected_rows: usize,
    max_edge_val: usize,
) -> std::result::Result<(), TcbError> {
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

pub fn read_csr(
    cur: &mut Cursor<'_>,
    name: &'static str,
    expected_rows: usize,
    max_edge: usize,
) -> Result<Csr> {
    let offsets = cur.read_u32_vec(name)?;
    let edges = cur.read_u32_vec(name)?;
    validate_csr_raw(name, &offsets, &edges, expected_rows, max_edge)
        .map_err(anyhow::Error::from)?;
    Ok(Csr { offsets, edges })
}

pub fn validate_utf8_strictly_sorted(fmt: &str, name: &str, keys: &[String]) -> Result<()> {
    for w in keys.windows(2) {
        if w[0].as_bytes() >= w[1].as_bytes() {
            bail!(
                "{fmt} `{name}` not strictly UTF-8 sorted/unique: `{}` >= `{}`",
                w[0],
                w[1]
            );
        }
    }
    Ok(())
}

#[inline]
pub fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

#[inline]
pub fn write_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub fn write_lp_str(out: &mut Vec<u8>, s: &str) {
    write_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

pub fn write_u32_slice(out: &mut Vec<u8>, xs: &[u32]) {
    write_u32(out, xs.len() as u32);
    for &x in xs {
        write_u32(out, x);
    }
}

pub fn write_csr(out: &mut Vec<u8>, csr: &Csr) {
    write_u32(out, csr.offsets.len() as u32);
    for &o in &csr.offsets {
        write_u32(out, o);
    }
    write_u32(out, csr.edges.len() as u32);
    for &e in &csr.edges {
        write_u32(out, e);
    }
}

/// Bounds-checked little-endian binary reader.
pub struct Cursor<'a> {
    buf: &'a [u8],
    pos: usize,
    fmt: &'static str,
}

impl<'a> Cursor<'a> {
    pub fn new(buf: &'a [u8], fmt: &'static str) -> Self {
        Self { buf, pos: 0, fmt }
    }

    #[inline]
    pub fn pos(&self) -> usize {
        self.pos
    }

    #[inline]
    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    pub fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        if n > self.remaining() {
            bail!(
                "{} unexpected EOF at offset {} (need {n})",
                self.fmt,
                self.pos
            );
        }
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }
}

/// Reads a little-endian `u32` at `offset` from `data` without panicking.
pub fn read_u32_le(data: &[u8], offset: usize) -> Result<u32> {
    let end = offset
        .checked_add(4)
        .ok_or_else(|| anyhow::anyhow!("wire u32 offset overflow at {offset}"))?;
    let bytes: [u8; 4] = data
        .get(offset..end)
        .ok_or_else(|| anyhow::anyhow!("wire truncated u32 at offset {offset}"))?
        .try_into()
        .map_err(|_| anyhow::anyhow!("wire u32 slice length mismatch at {offset}"))?;
    Ok(u32::from_le_bytes(bytes))
}

impl<'a> Cursor<'a> {
    pub fn read_u8(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    pub fn read_u32(&mut self) -> Result<u32> {
        let bytes: [u8; 4] = self
            .take(4)?
            .try_into()
            .map_err(|_| anyhow::anyhow!("{} truncated u32", self.fmt))?;
        Ok(u32::from_le_bytes(bytes))
    }

    pub fn read_u64(&mut self) -> Result<u64> {
        let bytes: [u8; 8] = self
            .take(8)?
            .try_into()
            .map_err(|_| anyhow::anyhow!("{} truncated u64", self.fmt))?;
        Ok(u64::from_le_bytes(bytes))
    }

    pub fn read_checked_count(&mut self, section: &str, min_bytes: usize) -> Result<usize> {
        let n = self.read_u32()? as usize;
        if n > self.remaining() / min_bytes.max(1) {
            bail!("{} `{section}` count {n} exceeds payload capacity", self.fmt);
        }
        Ok(n)
    }

    pub fn read_lp_str(&mut self) -> Result<String> {
        let n = self.read_u32()? as usize;
        let bytes = self.take(n)?;
        Ok(std::str::from_utf8(bytes)?.to_string())
    }

    pub fn read_u32_vec(&mut self, section: &str) -> Result<Vec<u32>> {
        let n = self.read_checked_count(section, 4)?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.read_u32()?);
        }
        Ok(out)
    }
}

pub fn read_sorted_keys(
    cur: &mut Cursor<'_>,
    fmt: &str,
    name: &str,
    strings: &[String],
) -> Result<Vec<String>> {
    let sids = cur.read_u32_vec(name)?;
    let mut keys = Vec::with_capacity(sids.len());
    for sid in sids {
        let s = strings.get(sid as usize).ok_or_else(|| {
            anyhow::anyhow!("{fmt} `{name}` sid {sid} >= {}", strings.len())
        })?;
        keys.push(s.clone());
    }
    validate_utf8_strictly_sorted(fmt, name, &keys)?;
    Ok(keys)
}

fn crc32_ieee_update(mut crc: u32, bytes: &[u8]) -> u32 {
    for &b in bytes {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    crc
}

pub fn crc32_ieee_two_part(head: &[u8], body: &[u8]) -> u32 {
    let crc = crc32_ieee_update(0xFFFF_FFFF, head);
    !crc32_ieee_update(crc, body)
}

pub fn crc32_ieee(bytes: &[u8]) -> u32 {
    !crc32_ieee_update(0xFFFF_FFFF, bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crc32_matches_standard_check_vector() {
        assert_eq!(crc32_ieee(b"123456789"), 0xCBF4_3926);
        assert_eq!(crc32_ieee_two_part(b"1234", b"56789"), 0xCBF4_3926);
    }

    #[test]
    fn csr_and_cursor_boundary_invariants() {
        let empty = Csr::default();
        assert_eq!(empty.len(), 0);
        assert!(empty.is_empty());
        assert!(empty.neighbors(0).is_empty());
        assert!(empty.neighbors(usize::MAX).is_empty());

        let csr = Csr::from_adj(&[vec![1, 2], vec![]]);
        assert_eq!(csr.len(), 2);
        assert!(!csr.is_empty());
        assert_eq!(csr.neighbors(0), &[1, 2]);
        assert!(csr.neighbors(1).is_empty());
        assert!(csr.neighbors(2).is_empty());
        let bad_inv = Csr {
            offsets: vec![0, 2, 1],
            edges: vec![0, 0],
        };
        assert!(bad_inv.neighbors(1).is_empty());
        let bad_oob = Csr {
            offsets: vec![0, 5],
            edges: vec![0, 0],
        };
        assert!(bad_oob.neighbors(0).is_empty());

        // Cursor::pos, read_u8, and read_checked_count (kills `/` -> `*` OOM guard bypass).
        let mut buf = Vec::new();
        buf.push(0xAB);
        write_u32(&mut buf, 2);
        buf.extend_from_slice(&[0u8; 8]);
        let mut cur = Cursor::new(&buf, "TEST");
        assert_eq!(cur.pos(), 0);
        assert_eq!(cur.read_u8().unwrap(), 0xAB);
        assert_eq!(cur.pos(), 1);
        assert_eq!(cur.read_checked_count("ok", 4).unwrap(), 2);

        let mut bad_buf = Vec::new();
        write_u32(&mut bad_buf, 3); // claims 3 × 4 = 12 bytes, only 8 bytes follow!
        bad_buf.extend_from_slice(&[0u8; 8]);
        let mut bad_cur = Cursor::new(&bad_buf, "TEST");
        assert!(bad_cur.read_checked_count("too_many", 4).is_err());
    }
}
