//! Ultra-fast binary (`BDLT` + zstd) and `bazel-diff`-compatible JSON snapshot formats,
//! plus O(N + M) sorted-merge diffing with rich target filtering.

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::Path;

use rustc_hash::FxHashSet;

use crate::graph::{BuildGraph, TargetKind};
use crate::hasher::{GraphHashes, hex_decode, hex_encode};

const MAGIC: &[u8; 4] = b"BDLT";
/// v3: injective TCB node/SCC Merkle hashing (no provenance header).
/// v4: adds authenticated `SnapshotProvenance` header (base SHA, query, flags, clean/partial state).
const FORMAT_VERSION_V3: u8 = 3;
const FORMAT_VERSION: u8 = 4;
const MAX_BDLT_DECOMPRESSED_BYTES: u64 = 256 * 1024 * 1024;
const MAX_BDLT_ENTRIES: usize = 5_000_000;
const MAX_BDLT_TAGS_PER_ENTRY: usize = 100_000;
const MAX_BDLT_STR_BYTES: usize = 16 * 1024 * 1024;

/// Authenticated provenance metadata embedded in `BDLT` v4 snapshots.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SnapshotProvenance {
    pub base_sha: String,
    pub query_expr: String,
    pub flags_hash: String,
    pub workspace_clean: bool,
    pub partial_keep_going: bool,
}

/// Output/input serialization format for target hash snapshots.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SnapshotFormat {
    Binary,
    Json,
}

/// A single target entry in a hash snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SnapshotEntry {
    pub label: String,
    pub hash: [u8; 32],
    pub kind: TargetKind,
    pub rule_class: String,
    pub tags: Vec<String>,
}

/// Sorted collection of target hashes for a Bazel workspace at a point in time.
#[derive(Debug, Clone)]
pub struct Snapshot {
    /// Sorted by `label` ascending for O(N + M) merge-diffing.
    pub entries: Vec<SnapshotEntry>,
    /// True when entries carry complete target metadata (`kind`, `rule_class`, `tags`).
    /// Legacy `bazel-diff` JSON snapshots set this to `false` so metadata-dependent filters fail closed.
    pub has_metadata: bool,
    /// Optional authenticated provenance (`BDLT` v4). `None` for legacy v3 / JSON snapshots.
    pub provenance: Option<SnapshotProvenance>,
}

impl Default for Snapshot {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            has_metadata: true,
            provenance: None,
        }
    }
}

impl Snapshot {
    /// Returns true iff this snapshot carries complete, clean, non-partial provenance matching
    /// `(base_sha, query_expr, flags_hash)` and may safely suppress conservative deletion fallbacks.
    pub fn provenance_matches(&self, base_sha: &str, query_expr: &str, flags_hash: &str) -> bool {
        let Some(p) = self.provenance.as_ref() else {
            return false;
        };
        !base_sha.is_empty()
            && base_sha != "HEAD"
            && p.workspace_clean
            && !p.partial_keep_going
            && p.base_sha == base_sha
            && p.query_expr == query_expr
            && p.flags_hash == flags_hash
    }
    /// Builds a sorted `Snapshot` from a `BuildGraph` and its computed `GraphHashes`.
    /// By default, excludes `ExternalStub` nodes that were not emitted as actual targets.
    pub fn from_graph(graph: &BuildGraph, hashes: &GraphHashes, rules_only: bool) -> Self {
        let mut entries = Vec::with_capacity(graph.nodes.len());
        for (i, node) in graph.nodes.iter().enumerate() {
            if node.kind == TargetKind::ExternalStub {
                continue;
            }
            if rules_only && node.kind != TargetKind::Rule {
                continue;
            }
            let label = graph.interner.resolve(node.label).to_owned();
            let rule_class = node
                .rule_class
                .map(|s| graph.interner.resolve(s).to_owned())
                .unwrap_or_default();
            let tags = node
                .tags
                .iter()
                .map(|&s| graph.interner.resolve(s).to_owned())
                .collect();
            entries.push(SnapshotEntry {
                label,
                hash: hashes.node_hashes[i],
                kind: node.kind,
                rule_class,
                tags,
            });
        }
        entries.sort_unstable_by(|a, b| a.label.cmp(&b.label));
        Self {
            entries,
            has_metadata: true,
            provenance: None,
        }
    }

    /// Writes the snapshot to `path` in either zstd-compressed `BDLT` binary or `bazel-diff` JSON format.
    pub fn write_to_path(&self, path: &Path, format: SnapshotFormat) -> io::Result<()> {
        let file = File::create(path)?;
        let writer = BufWriter::with_capacity(256 * 1024, file);
        match format {
            SnapshotFormat::Binary => self.write_binary(writer),
            SnapshotFormat::Json => self.write_json(writer),
        }
    }

    /// Atomically writes the snapshot to `path` via a sibling temp file + `rename`.
    /// Creates parent directories if they do not exist.
    pub fn write_to_path_atomic(&self, path: &Path, format: SnapshotFormat) -> io::Result<()> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static COUNTER: AtomicU64 = AtomicU64::new(0);

        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent)?;
            }
        }
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let file_name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("snapshot");
        let tmp_name = format!(".{file_name}.tmp.{}.{seq}", std::process::id());
        let tmp_path = path.with_file_name(tmp_name);

        let write_res = (|| -> io::Result<()> {
            let file = File::create(&tmp_path)?;
            let mut writer = BufWriter::with_capacity(256 * 1024, file);
            match format {
                SnapshotFormat::Binary => self.write_binary(&mut writer)?,
                SnapshotFormat::Json => self.write_json(&mut writer)?,
            }
            writer.flush()?;
            writer.get_ref().sync_all()?;
            Ok(())
        })();

        if let Err(err) = write_res {
            let _ = std::fs::remove_file(&tmp_path);
            return Err(err);
        }
        if let Err(err) = std::fs::rename(&tmp_path, path) {
            let _ = std::fs::remove_file(&tmp_path);
            return Err(err);
        }
        #[cfg(unix)]
        if let Some(parent) = path.parent() {
            let dir = if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            };
            if let Ok(df) = File::open(dir) {
                let _ = df.sync_all();
            }
        }
        Ok(())
    }

    /// Reads a snapshot from `path`, auto-detecting `BDLT` binary vs JSON format.
    pub fn read_from_path(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let mut reader = BufReader::with_capacity(256 * 1024, file);
        let mut peek = [0u8; 4];
        let n = reader.read(&mut peek)?;
        if n == 4 && &peek == MAGIC {
            Self::read_binary_after_magic(reader)
        } else {
            // Re-open or chain the peeked bytes for JSON parsing.
            let chained = io::Read::chain(&peek[..n], reader);
            Self::read_json(chained)
        }
    }

    pub fn write_binary<W: Write>(&self, mut out: W) -> io::Result<()> {
        out.write_all(MAGIC)?;
        out.write_all(&[FORMAT_VERSION])?;
        let mut encoder = zstd::Encoder::new(out, 3)?;
        match &self.provenance {
            Some(p) => {
                encoder.write_all(&[1u8])?;
                write_str(&mut encoder, &p.base_sha)?;
                write_str(&mut encoder, &p.query_expr)?;
                write_str(&mut encoder, &p.flags_hash)?;
                encoder.write_all(&[u8::from(p.workspace_clean), u8::from(p.partial_keep_going)])?;
            }
            None => {
                encoder.write_all(&[0u8])?;
            }
        }
        encoder.write_all(&(self.entries.len() as u64).to_le_bytes())?;
        for e in &self.entries {
            write_str(&mut encoder, &e.label)?;
            encoder.write_all(&e.hash)?;
            encoder.write_all(&[kind_to_u8(e.kind)])?;
            write_str(&mut encoder, &e.rule_class)?;
            encoder.write_all(&(e.tags.len() as u32).to_le_bytes())?;
            for tag in &e.tags {
                write_str(&mut encoder, tag)?;
            }
        }
        encoder.finish()?;
        Ok(())
    }

    fn read_binary_after_magic<R: Read>(mut input: R) -> io::Result<Self> {
        let mut ver = [0u8; 1];
        input.read_exact(&mut ver)?;
        if ver[0] != FORMAT_VERSION && ver[0] != FORMAT_VERSION_V3 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unsupported BDLT snapshot version: {}", ver[0]),
            ));
        }
        let mut decoder = zstd::Decoder::new(input)?.take(MAX_BDLT_DECOMPRESSED_BYTES + 1);
        let provenance = if ver[0] == FORMAT_VERSION {
            let mut has_prov = [0u8; 1];
            decoder.read_exact(&mut has_prov)?;
            match has_prov[0] {
                0 => None,
                1 => {
                    let base_sha = read_str(&mut decoder)?;
                    let query_expr = read_str(&mut decoder)?;
                    let flags_hash = read_str(&mut decoder)?;
                    let mut flags = [0u8; 2];
                    decoder.read_exact(&mut flags)?;
                    Some(SnapshotProvenance {
                        base_sha,
                        query_expr,
                        flags_hash,
                        workspace_clean: flags[0] != 0,
                        partial_keep_going: flags[1] != 0,
                    })
                }
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid BDLT provenance flag: {other}"),
                    ));
                }
            }
        } else {
            None
        };
        let mut count_buf = [0u8; 8];
        decoder.read_exact(&mut count_buf)?;
        let raw_count = u64::from_le_bytes(count_buf);
        let count = usize::try_from(raw_count).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "BDLT entry count overflows usize")
        })?;
        if count > MAX_BDLT_ENTRIES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("BDLT entry count {count} exceeds cap {MAX_BDLT_ENTRIES}"),
            ));
        }
        let mut entries = Vec::with_capacity(count.min(4096));

        for _ in 0..count {
            let label = read_str(&mut decoder)?;
            let mut hash = [0u8; 32];
            decoder.read_exact(&mut hash)?;
            let mut kind_buf = [0u8; 1];
            decoder.read_exact(&mut kind_buf)?;
            let kind = u8_to_kind(kind_buf[0]).ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("unknown TargetKind byte in BDLT snapshot: {}", kind_buf[0]),
                )
            })?;
            let rule_class = read_str(&mut decoder)?;
            let mut tag_cnt_buf = [0u8; 4];
            decoder.read_exact(&mut tag_cnt_buf)?;
            let tag_cnt = u32::from_le_bytes(tag_cnt_buf) as usize;
            if tag_cnt > MAX_BDLT_TAGS_PER_ENTRY {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("BDLT tag count {tag_cnt} exceeds cap {MAX_BDLT_TAGS_PER_ENTRY}"),
                ));
            }
            let mut tags = Vec::with_capacity(tag_cnt.min(64));
            for _ in 0..tag_cnt {
                tags.push(read_str(&mut decoder)?);
            }
            entries.push(SnapshotEntry {
                label,
                hash,
                kind,
                rule_class,
                tags,
            });
        }
        // Reject understated entry counts / trailing bytes after declared records.
        let mut trailing = [0u8; 1];
        if decoder.read(&mut trailing)? != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "trailing bytes after BDLT snapshot entries",
            ));
        }
        crate::tcb::validate_sorted_labels(entries.iter().map(|e| e.label.as_str()))
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        Ok(Self {
            entries,
            has_metadata: true,
            provenance,
        })
    }

    pub fn write_json<W: Write>(&self, out: W) -> io::Result<()> {
        let mut map = BTreeMap::new();
        for e in &self.entries {
            map.insert(e.label.as_str(), hex_encode(&e.hash));
        }
        serde_json::to_writer_pretty(out, &map)
            .map_err(|e| io::Error::new(io::ErrorKind::Other, e))
    }

    fn read_json<R: Read>(input: R) -> io::Result<Self> {
        use serde::de::{self, Deserializer, MapAccess, Visitor};

        struct StrictSnapshotMap(BTreeMap<String, [u8; 32]>);

        impl<'de> serde::Deserialize<'de> for StrictSnapshotMap {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct MapVisitor;
                impl<'de> Visitor<'de> for MapVisitor {
                    type Value = StrictSnapshotMap;
                    fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                        f.write_str("a JSON object mapping target labels to 64-hex BLAKE3 digests")
                    }
                    fn visit_map<M: MapAccess<'de>>(self, mut access: M) -> Result<Self::Value, M::Error> {
                        let mut map = BTreeMap::new();
                        while let Some((label, hex_hash)) = access.next_entry::<String, String>()? {
                            if map.contains_key(&label) {
                                return Err(de::Error::custom(format!(
                                    "duplicate label `{label}` in JSON snapshot"
                                )));
                            }
                            let hash = hex_decode(&hex_hash).ok_or_else(|| {
                                de::Error::custom(format!(
                                    "invalid 64-hex BLAKE3 digest for `{label}`: `{hex_hash}`"
                                ))
                            })?;
                            map.insert(label, hash);
                        }
                        Ok(StrictSnapshotMap(map))
                    }
                }
                deserializer.deserialize_map(MapVisitor)
            }
        }

        let StrictSnapshotMap(map) = serde_json::from_reader(input)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        let mut entries = Vec::with_capacity(map.len());
        for (label, hash) in map {
            entries.push(SnapshotEntry {
                label,
                hash,
                kind: TargetKind::Rule,
                rule_class: String::new(),
                tags: Vec::new(),
            });
        }
        Ok(Self {
            entries,
            has_metadata: false,
            provenance: None,
        })
    }
}

fn write_str<W: Write>(w: &mut W, s: &str) -> io::Result<()> {
    let bytes = s.as_bytes();
    w.write_all(&(bytes.len() as u32).to_le_bytes())?;
    w.write_all(bytes)
}

fn read_str<R: Read>(r: &mut R) -> io::Result<String> {
    let mut len_buf = [0u8; 4];
    r.read_exact(&mut len_buf)?;
    let len = u32::from_le_bytes(len_buf) as usize;
    if len > MAX_BDLT_STR_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("BDLT string length {len} exceeds cap {MAX_BDLT_STR_BYTES}"),
        ));
    }
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    String::from_utf8(buf).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

fn kind_to_u8(k: TargetKind) -> u8 {
    match k {
        TargetKind::Rule => 1,
        TargetKind::SourceFile => 2,
        TargetKind::GeneratedFile => 3,
        TargetKind::PackageGroup => 4,
        TargetKind::EnvironmentGroup => 5,
        TargetKind::ExternalStub => 6,
    }
}

fn u8_to_kind(v: u8) -> Option<TargetKind> {
    match v {
        1 => Some(TargetKind::Rule),
        2 => Some(TargetKind::SourceFile),
        3 => Some(TargetKind::GeneratedFile),
        4 => Some(TargetKind::PackageGroup),
        5 => Some(TargetKind::EnvironmentGroup),
        6 => Some(TargetKind::ExternalStub),
        _ => None,
    }
}

/// Filter criteria for `diff_snapshots`.
#[derive(Debug, Clone, Default)]
pub struct DiffFilter {
    /// If non-empty, only include targets whose `kind` is in this list.
    pub target_kinds: Vec<TargetKind>,
    /// If non-empty, only include targets whose `rule_class` matches one of these prefixes/globs (supports trailing `*` or leading `*`).
    pub rule_classes: Vec<String>,
    /// If non-empty, target must have at least one of these tags.
    pub include_tags: Vec<String>,
    /// Target must not have any of these tags.
    pub exclude_tags: Vec<String>,
    /// Explicit labels (e.g. expanded from `--include-suite`) exempted from `"manual"` tag exclusion.
    pub allow_manual_labels: FxHashSet<String>,
}

impl DiffFilter {
    pub fn matches(&self, entry: &SnapshotEntry) -> bool {
        if !self.target_kinds.is_empty() && !self.target_kinds.contains(&entry.kind) {
            return false;
        }
        let allow_manual = |lbl: &str| self.allow_manual_labels.contains(lbl);
        let tcb_filter = crate::tcb::TargetFilter {
            rule_classes: &self.rule_classes,
            include_tags: &self.include_tags,
            exclude_tags: &self.exclude_tags,
            allow_manual_label: &allow_manual,
            drop_test_suites: false,
        };
        crate::tcb::target_matches_filter(&entry.label, &entry.rule_class, &entry.tags, &tcb_filter)
    }
}

/// Result of diffing two `Snapshot`s.
#[derive(Debug, Clone, Default)]
pub struct DiffResult {
    pub added: Vec<String>,
    pub modified: Vec<String>,
    pub removed: Vec<String>,
}

impl DiffResult {
    /// Returns all impacted targets (added + modified), sorted.
    pub fn impacted(&self) -> Vec<&str> {
        let mut out: Vec<&str> = self
            .added
            .iter()
            .chain(self.modified.iter())
            .map(String::as_str)
            .collect();
        out.sort_unstable();
        out
    }
}

/// Fallible, verified O(N + M) sorted merge diff between `starting` and `final_snap`.
/// Returns `Err` if either snapshot has unsorted/duplicate labels, OR if metadata-dependent
/// filters (`rule_classes`, `include_tags`, `exclude_tags`) are applied to metadata-less JSON snapshots.
pub fn try_diff_snapshots(
    starting: &Snapshot,
    final_snap: &Snapshot,
    filter: &DiffFilter,
) -> Result<DiffResult, crate::tcb::TcbError> {
    let needs_metadata = !filter.target_kinds.is_empty()
        || !filter.rule_classes.is_empty()
        || !filter.include_tags.is_empty()
        || !filter.exclude_tags.is_empty();
    if needs_metadata && (!starting.has_metadata || !final_snap.has_metadata) {
        return Err(crate::tcb::TcbError::MissingSnapshotMetadata);
    }
    let diff = crate::tcb::diff_sorted_entries(
        &starting.entries,
        &final_snap.entries,
        |e| e.label.as_str(),
        |e| &e.hash,
        |e| filter.matches(e),
    )?;
    Ok(DiffResult {
        added: diff.added,
        modified: diff.modified,
        removed: diff.removed,
    })
}

/// Performs an O(N + M) sorted merge diff between `starting` and `final_snap`.
/// Panics if inputs violate the strictly-sorted unique-label precondition (use `try_diff_snapshots`
/// for fallible handling of untrusted snapshots).
pub fn diff_snapshots(
    starting: &Snapshot,
    final_snap: &Snapshot,
    filter: &DiffFilter,
) -> DiffResult {
    try_diff_snapshots(starting, final_snap, filter)
        .expect("Snapshot entries must be strictly sorted with unique labels")
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::NamedTempFile;

    #[test]
    fn binary_and_json_roundtrip_and_diff() {
        let s1 = Snapshot {
            entries: vec![
                SnapshotEntry {
                    label: "//a:lib".into(),
                    hash: [1u8; 32],
                    kind: TargetKind::Rule,
                    rule_class: "rust_library".into(),
                    tags: vec!["fast".into()],
                },
                SnapshotEntry {
                    label: "//b:test".into(),
                    hash: [2u8; 32],
                    kind: TargetKind::Rule,
                    rule_class: "rust_test".into(),
                    tags: vec!["unit".into()],
                },
            ],
            has_metadata: true,
            provenance: None,
        };
        let s2 = Snapshot {
            entries: vec![
                SnapshotEntry {
                    label: "//a:lib".into(),
                    hash: [1u8; 32],
                    kind: TargetKind::Rule,
                    rule_class: "rust_library".into(),
                    tags: vec!["fast".into()],
                },
                SnapshotEntry {
                    label: "//b:test".into(),
                    hash: [9u8; 32],
                    kind: TargetKind::Rule,
                    rule_class: "rust_test".into(),
                    tags: vec!["unit".into()],
                },
                SnapshotEntry {
                    label: "//c:new_test".into(),
                    hash: [3u8; 32],
                    kind: TargetKind::Rule,
                    rule_class: "rust_test".into(),
                    tags: vec!["manual".into()],
                },
            ],
            has_metadata: true,
            provenance: None,
        };

        let bin_file = NamedTempFile::new().unwrap();
        s1.write_to_path(bin_file.path(), SnapshotFormat::Binary).unwrap();
        let loaded_bin = Snapshot::read_from_path(bin_file.path()).unwrap();
        assert_eq!(loaded_bin.entries, s1.entries);

        let json_file = NamedTempFile::new().unwrap();
        s2.write_to_path(json_file.path(), SnapshotFormat::Json).unwrap();
        let loaded_json = Snapshot::read_from_path(json_file.path()).unwrap();
        assert_eq!(loaded_json.entries.len(), 3);

        let filter = DiffFilter {
            exclude_tags: vec!["manual".into()],
            ..Default::default()
        };
        let diff = diff_snapshots(&s1, &s2, &filter);
        assert_eq!(diff.modified, vec!["//b:test"]);
        assert!(diff.added.is_empty());
        assert!(diff.removed.is_empty());

        // Suite-exempted manual label should pass through while other manual labels remain excluded.
        let mut allow_manual = FxHashSet::default();
        allow_manual.insert("//c:new_test".to_string());
        let suite_filter = DiffFilter {
            exclude_tags: vec!["manual".into()],
            allow_manual_labels: allow_manual,
            ..Default::default()
        };
        let diff_suite = diff_snapshots(&s1, &s2, &suite_filter);
        assert_eq!(diff_suite.added, vec!["//c:new_test"]);
        assert_eq!(diff_suite.modified, vec!["//b:test"]);
    }
    // Atomic publication, concurrency, and provenance roundtrip tests live in
    // `tests/nemesis_system.rs` and `tests/nemesis_model.rs`.
}
