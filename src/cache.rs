//! Persistent `(mtime_ns, size, ino) -> [u8; 32]` BLAKE3 stat cache.
//!
//! Skips re-reading unchanged source files from disk on incremental runs.
//! Stored in a compact zstd-compressed binary file (`BDLC` v1).

use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::Path;
use std::time::UNIX_EPOCH;

use rustc_hash::FxHashMap;

use crate::hasher::hash_file;

const MAGIC: &[u8; 4] = b"BDLC";
const VERSION: u8 = 2;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FileStatKey {
    pub mtime_ns: i128,
    pub size: u64,
    pub ino: u64,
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
        let file = File::create(path)?;
        self.write_to(BufWriter::with_capacity(256 * 1024, file))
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
    pub fn hash_or_get(&self, path: &Path) -> io::Result<([u8; 32], Option<FileStatKey>, bool)> {
        let Some(key) = stat_key(path)? else {
            let digest = hash_file(path)?;
            return Ok((digest, None, false));
        };
        let path_str = path.to_string_lossy();
        if let Some(&(cached_key, digest)) = self.entries.get(path_str.as_ref()) {
            if cached_key == key {
                return Ok((digest, Some(key), true));
            }
        }
        let digest = hash_file(path)?;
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
            enc.write_all(&key.size.to_le_bytes())?;
            enc.write_all(&key.ino.to_le_bytes())?;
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
        let mut dec = zstd::Decoder::new(input)?;
        let mut cnt_buf = [0u8; 8];
        dec.read_exact(&mut cnt_buf)?;
        let cnt = u64::from_le_bytes(cnt_buf) as usize;
        let mut entries = FxHashMap::with_capacity_and_hasher(cnt, Default::default());

        let mut u32_buf = [0u8; 4];
        let mut i128_buf = [0u8; 16];
        let mut u64_buf = [0u8; 8];
        let mut digest = [0u8; 32];

        for _ in 0..cnt {
            dec.read_exact(&mut u32_buf)?;
            let len = u32::from_le_bytes(u32_buf) as usize;
            let mut sbuf = vec![0u8; len];
            dec.read_exact(&mut sbuf)?;
            let path = String::from_utf8(sbuf)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;

            dec.read_exact(&mut i128_buf)?;
            let mtime_ns = i128::from_le_bytes(i128_buf);
            dec.read_exact(&mut u64_buf)?;
            let size = u64::from_le_bytes(u64_buf);
            dec.read_exact(&mut u64_buf)?;
            let ino = u64::from_le_bytes(u64_buf);
            let mut exec_buf = [0u8; 1];
            dec.read_exact(&mut exec_buf)?;
            let exec = exec_buf[0] != 0;
            dec.read_exact(&mut digest)?;

            entries.insert(path, (FileStatKey { mtime_ns, size, ino, exec }, digest));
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
    let (ino, exec) = (
        std::os::unix::fs::MetadataExt::ino(&meta),
        (std::os::unix::fs::PermissionsExt::mode(&meta.permissions()) & 0o100) != 0,
    );
    #[cfg(not(unix))]
    let (ino, exec) = (0u64, false);

    Ok(Some(FileStatKey {
        mtime_ns,
        size: meta.len(),
        ino,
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
        let (h1, key1, hit1) = cache.hash_or_get(&f).unwrap();
        assert!(!hit1);
        cache.insert(&f, key1.unwrap(), h1);
        cache.save(&cache_file).unwrap();

        let loaded = FileHashCache::load(&cache_file);
        let (h2, _, hit2) = loaded.hash_or_get(&f).unwrap();
        assert!(hit2);
        assert_eq!(h1, h2);

        // Changing content & size invalidates cache.
        fs::write(&f, "hello world!").unwrap();
        let (h3, _, hit3) = loaded.hash_or_get(&f).unwrap();
        assert!(!hit3);
        assert_ne!(h1, h3);
    }
}
