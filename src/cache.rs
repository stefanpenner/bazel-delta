//! Persistent `(mtime_ns, ctime_ns, size, ino, dev, exec) -> [u8; 32]` BLAKE3 stat cache.
//!
//! Skips re-reading unchanged source files from disk on incremental runs.
//! Stored in a compact zstd-compressed binary file (`BDLC` v3), written atomically.

use std::fs::{self, File};
use std::io::{self, BufReader, Read, Write};
use std::path::Path;
use std::time::UNIX_EPOCH;

use rustc_hash::FxHashMap;

use crate::fs_atomic::write_atomic_with;

const MAGIC: &[u8; 4] = b"BDLC";
const VERSION: u8 = 3;
/// Holds `MAX_BDLC_ENTRIES` entries with paths of up to 175 bytes each on average.
const MAX_BDLC_DECOMPRESSED_BYTES: u64 = 512 * 1024 * 1024;
const MAX_BDLC_ENTRIES: usize = 2_000_000;
const MAX_BDLC_PATH_BYTES: usize = 1024 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FileStatKey {
    pub mtime_ns: i128,
    pub ctime_ns: i128,
    pub size: u64,
    pub ino: u64,
    pub dev: u64,
    pub exec: bool,
}

#[derive(Debug, Clone, Default)]
pub struct FileHashCache {
    entries: FxHashMap<String, (FileStatKey, [u8; 32])>,
}

impl FileHashCache {
    pub fn load(path: &Path) -> Self {
        let file = match File::open(path) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Self::default(),
            Err(e) => {
                tracing::warn!(path = %path.display(), error = %e, "failed to open stat cache; starting fresh");
                return Self::default();
            }
        };
        match Self::read_from(BufReader::with_capacity(256 * 1024, file)) {
            Ok(cache) => cache,
            Err(e) => {
                tracing::warn!(path = %path.display(), error = %e, "invalid stat cache; starting fresh");
                Self::default()
            }
        }
    }

    pub fn save(&self, path: &Path) -> io::Result<()> {
        write_atomic_with(path, 256 * 1024, |w| self.write_to(w))
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns cached hash if `(mtime_ns, size, ino, exec)` matches.
    pub fn lookup(&self, path: &Path) -> Option<([u8; 32], FileStatKey)> {
        let key = stat_key(path).ok()??;
        let path_str = path.to_string_lossy();
        let &(cached_key, digest) = self.entries.get(path_str.as_ref())?;
        if cached_key == key {
            Some((digest, key))
        } else {
            None
        }
    }

    /// Hashes `path` using the cache if valid; returns `(digest, Option<FileStatKey>, cache_hit)`.
    /// Directories and symlinks bypass the stat cache so nested/target edits are never missed.
    pub fn hash_or_get_with<F>(
        &self,
        path: &Path,
        compute: F,
    ) -> io::Result<([u8; 32], Option<FileStatKey>, bool)>
    where
        F: FnOnce(&Path) -> io::Result<[u8; 32]>,
    {
        let Some(key) = stat_key(path)? else {
            let digest = compute(path)?;
            return Ok((digest, None, false));
        };
        let path_str = path.to_string_lossy();
        if let Some(&(cached_key, digest)) = self.entries.get(path_str.as_ref()) {
            if cached_key == key {
                return Ok((digest, Some(key), true));
            }
        }
        let digest = compute(path)?;
        Ok((digest, Some(key), false))
    }

    pub fn insert(&mut self, path: &Path, key: FileStatKey, digest: [u8; 32]) {
        self.entries
            .insert(path.to_string_lossy().into_owned(), (key, digest));
    }

    fn write_to<W: Write>(&self, mut out: W) -> io::Result<()> {
        out.write_all(MAGIC)?;
        out.write_all(&[VERSION])?;
        let mut enc = zstd::Encoder::new(out, 1)?;
        enc.write_all(&(self.entries.len() as u64).to_le_bytes())?;
        for (path, (key, digest)) in &self.entries {
            let b = path.as_bytes();
            enc.write_all(&(b.len() as u32).to_le_bytes())?;
            enc.write_all(b)?;
            enc.write_all(&key.mtime_ns.to_le_bytes())?;
            enc.write_all(&key.ctime_ns.to_le_bytes())?;
            enc.write_all(&key.size.to_le_bytes())?;
            enc.write_all(&key.ino.to_le_bytes())?;
            enc.write_all(&key.dev.to_le_bytes())?;
            enc.write_all(&[u8::from(key.exec)])?;
            enc.write_all(digest)?;
        }
        enc.finish()?;
        Ok(())
    }

    fn read_from<R: Read>(mut input: R) -> io::Result<Self> {
        let mut hdr = [0u8; 5];
        input.read_exact(&mut hdr)?;
        if &hdr[..4] != MAGIC || hdr[4] != VERSION {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "bad BDLC header"));
        }
        let mut dec = zstd::Decoder::new(input)?.take(MAX_BDLC_DECOMPRESSED_BYTES + 1);
        let mut cnt_buf = [0u8; 8];
        dec.read_exact(&mut cnt_buf)?;
        let raw_cnt = u64::from_le_bytes(cnt_buf);
        let cnt = usize::try_from(raw_cnt).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "BDLC entry count overflows usize")
        })?;
        if cnt > MAX_BDLC_ENTRIES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("BDLC entry count {cnt} exceeds cap {MAX_BDLC_ENTRIES}"),
            ));
        }
        let mut entries = FxHashMap::with_capacity_and_hasher(cnt.min(4096), Default::default());

        let mut u32_buf = [0u8; 4];
        let mut i128_buf = [0u8; 16];
        let mut u64_buf = [0u8; 8];
        let mut digest = [0u8; 32];

        for _ in 0..cnt {
            dec.read_exact(&mut u32_buf)?;
            let len = u32::from_le_bytes(u32_buf) as usize;
            if len > MAX_BDLC_PATH_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("BDLC path length {len} exceeds cap {MAX_BDLC_PATH_BYTES}"),
                ));
            }
            let mut sbuf = Vec::with_capacity(len.min(4096));
            dec.by_ref().take(len as u64).read_to_end(&mut sbuf)?;
            if sbuf.len() != len {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    format!(
                        "truncated BDLC path: expected {len} bytes, got {}",
                        sbuf.len()
                    ),
                ));
            }
            let path = String::from_utf8(sbuf)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;

            dec.read_exact(&mut i128_buf)?;
            let mtime_ns = i128::from_le_bytes(i128_buf);
            dec.read_exact(&mut i128_buf)?;
            let ctime_ns = i128::from_le_bytes(i128_buf);
            dec.read_exact(&mut u64_buf)?;
            let size = u64::from_le_bytes(u64_buf);
            dec.read_exact(&mut u64_buf)?;
            let ino = u64::from_le_bytes(u64_buf);
            dec.read_exact(&mut u64_buf)?;
            let dev = u64::from_le_bytes(u64_buf);
            let mut exec_buf = [0u8; 1];
            dec.read_exact(&mut exec_buf)?;
            let exec = match exec_buf[0] {
                0 => false,
                1 => true,
                other => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("invalid BDLC exec flag: {other}"),
                    ));
                }
            };
            dec.read_exact(&mut digest)?;

            if entries
                .insert(
                    path,
                    (
                        FileStatKey {
                            mtime_ns,
                            ctime_ns,
                            size,
                            ino,
                            dev,
                            exec,
                        },
                        digest,
                    ),
                )
                .is_some()
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "duplicate path entry in BDLC stat cache",
                ));
            }
        }

        let mut trailing = [0u8; 1];
        if dec.read(&mut trailing)? != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "trailing bytes after BDLC stat cache entries",
            ));
        }

        Ok(Self { entries })
    }
}

fn stat_key(path: &Path) -> io::Result<Option<FileStatKey>> {
    let meta = fs::symlink_metadata(path)?;
    if !meta.file_type().is_file() {
        return Ok(None);
    }
    let mtime_ns = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_nanos() as i128)
        .unwrap_or(0);
    #[cfg(unix)]
    let (ctime_ns, ino, dev, exec) = {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let ctime_ns = i128::from(meta.ctime()) * 1_000_000_000 + i128::from(meta.ctime_nsec());
        (
            ctime_ns,
            meta.ino(),
            meta.dev(),
            (meta.permissions().mode() & 0o100) != 0,
        )
    };
    #[cfg(not(unix))]
    let (ctime_ns, ino, dev, exec) = (0i128, 0u64, 0u64, false);

    Ok(Some(FileStatKey {
        mtime_ns,
        ctime_ns,
        size: meta.len(),
        ino,
        dev,
        exec,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    #[test]
    fn stat_cache_hit_and_invalidation() {
        let dir = TempDir::new().unwrap();
        let f = dir.path().join("a.txt");
        let cache_file = dir.path().join(".bazel-delta-cache");
        fs::write(&f, "hello").unwrap();

        let mut cache = FileHashCache::default();
        assert!(cache.is_empty());
        assert_eq!(cache.len(), 0);
        assert!(cache.lookup(&f).is_none());
        let (h1, key1, hit1) = cache.hash_or_get(&f).unwrap();
        assert!(!hit1);
        #[cfg(unix)]
        assert!(!key1.unwrap().exec, "regular 0o644 file must report exec=false");
        cache.insert(&f, key1.unwrap(), h1);
        assert!(!cache.is_empty());
        assert_eq!(cache.len(), 1);
        cache.save(&cache_file).unwrap();

        let loaded = FileHashCache::load(&cache_file);
        assert_eq!(loaded.len(), 1);
        assert_eq!(loaded.lookup(&f).map(|(d, _)| d), Some(h1));
        let (h2, _, hit2) = loaded.hash_or_get(&f).unwrap();
        assert!(hit2);
        assert_eq!(h1, h2);

        // Exec-bit toggle invalidates lookup & hash_or_get on Unix.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&f, fs::Permissions::from_mode(0o755)).unwrap();
            assert!(loaded.lookup(&f).is_none());
            let (h_exec, key_exec, hit_exec) = loaded.hash_or_get(&f).unwrap();
            assert!(!hit_exec);
            assert!(key_exec.unwrap().exec);
            assert_ne!(h1, h_exec);
            fs::set_permissions(&f, fs::Permissions::from_mode(0o644)).unwrap();
        }

        // Changing content & size invalidates cache.
        fs::write(&f, "hello world!").unwrap();
        assert!(loaded.lookup(&f).is_none());
        let (h3, _, hit3) = loaded.hash_or_get(&f).unwrap();
        assert!(!hit3);
        assert_ne!(h1, h3);

        // Bad version (valid magic) & bad magic (valid version) both rejected by read_from.
        let mut raw = fs::read(&cache_file).unwrap();
        let mut bad_ver = raw.clone();
        bad_ver[4] = VERSION + 1;
        assert!(FileHashCache::read_from(&bad_ver[..]).is_err());
        raw[0] = b'X';
        assert!(FileHashCache::read_from(&raw[..]).is_err());

        // Oversized entry count and oversized path length caps must fail closed (> MAX).
        let encode_bdlc = |payload: &[u8]| -> Vec<u8> {
            let mut framed = Vec::new();
            framed.extend_from_slice(MAGIC);
            framed.push(VERSION);
            let mut enc = zstd::Encoder::new(&mut framed, 1).unwrap();
            enc.write_all(payload).unwrap();
            enc.finish().unwrap();
            framed
        };
        let huge_cnt = encode_bdlc(&((MAX_BDLC_ENTRIES as u64) + 1).to_le_bytes());
        assert!(FileHashCache::read_from(&huge_cnt[..]).is_err());
        let mut huge_path = Vec::new();
        huge_path.extend_from_slice(&1u64.to_le_bytes());
        huge_path.extend_from_slice(&((MAX_BDLC_PATH_BYTES as u32) + 1).to_le_bytes());
        assert!(FileHashCache::read_from(&encode_bdlc(&huge_path)[..]).is_err());

        // Missing file vs unreadable directory both fail closed to empty cache.
        assert!(FileHashCache::load(&dir.path().join("missing.bdlc")).is_empty());
        assert!(FileHashCache::load(dir.path()).is_empty());
    }
}
