//! Single owner for atomic same-directory file writes (`tmp -> fsync -> rename -> sync_dir`).

use std::fs::{self, File, OpenOptions};
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const MAX_TMP_RETRIES: usize = 4096;

/// Best-effort parent-directory sync after an atomic rename.
pub fn sync_parent_dir(path: &Path) {
    #[cfg(unix)]
    if let Some(parent) = path.parent() {
        let dir = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        if let Ok(d) = File::open(dir) {
            let _ = d.sync_all();
        }
    }
    #[cfg(not(unix))]
    let _ = path;
}

/// Fails a write that would pass `left` bytes, so a file its reader must reject is never published.
pub struct Capped<W> {
    pub inner: W,
    pub left: u64,
}

impl<W: Write> Write for Capped<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() as u64 > self.left {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "payload exceeds the size limit of its reader",
            ));
        }
        let n = self.inner.write(buf)?;
        self.left -= n as u64;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

/// Atomically writes an encoded index, zstd-compressed if `compress` is set or `path` ends in
/// `.zst`. `max_bytes` is the reader's limit on the uncompressed payload.
pub fn write_payload_atomic(
    path: &Path,
    bytes: &[u8],
    compress: bool,
    max_bytes: u64,
) -> io::Result<()> {
    if bytes.len() as u64 > max_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("payload of {} bytes exceeds the reader limit of {max_bytes}", bytes.len()),
        ));
    }
    let use_zst = compress || path.extension().is_some_and(|e| e == "zst");
    write_atomic_with(path, 256 * 1024, |w| {
        if use_zst {
            let mut enc = zstd::Encoder::new(w, 3)?;
            enc.write_all(bytes)?;
            enc.finish()?;
            Ok(())
        } else {
            w.write_all(bytes)
        }
    })
}

/// Atomically writes `path` by streaming into a sibling temp file, syncing, renaming, and syncing parent dir.
pub fn write_atomic_with<F>(path: &Path, buf_capacity: usize, write_fn: F) -> io::Result<()>
where
    F: FnOnce(&mut BufWriter<File>) -> io::Result<()>,
{
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("artifact");
    let pid = std::process::id();
    let (tmp, file) = {
        let mut created = None;
        for _ in 0..MAX_TMP_RETRIES {
            let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let candidate = path.with_file_name(format!(".{name}.tmp.{pid}.{seq}"));
            match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&candidate)
            {
                Ok(file) => {
                    created = Some((candidate, file));
                    break;
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
        created.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!(
                    "exhausted {MAX_TMP_RETRIES} unique temp-file attempts for {}",
                    path.display()
                ),
            )
        })?
    };
    let write_res = (|| -> io::Result<()> {
        let mut writer = BufWriter::with_capacity(buf_capacity, file);
        write_fn(&mut writer)?;
        writer.flush()?;
        writer.get_ref().sync_all()?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    if let Err(err) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    sync_parent_dir(path);
    Ok(())
}

/// Atomically writes raw `bytes` to `path`.
pub fn write_atomic_bytes(path: &Path, bytes: &[u8]) -> io::Result<()> {
    write_atomic_with(path, bytes.len().clamp(4096, 256 * 1024), |w| {
        w.write_all(bytes)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capped_accepts_the_exact_limit_and_flushes_its_inner_writer() {
        let mut w = Capped { inner: BufWriter::new(Vec::new()), left: 4 };
        w.write_all(b"ab").unwrap();
        w.write_all(b"cd").unwrap();
        w.flush().unwrap();
        assert_eq!(w.inner.get_ref(), b"abcd");
        assert!(w.write_all(b"e").is_err());
    }

    #[test]
    fn write_atomic_creates_nested_parents_skips_existing_tmp_and_fails_non_eexist() {
        let dir = tempfile::tempdir().unwrap();

        // 1. Creates missing nested parent directories and writes exact bytes.
        let nested = dir.path().join("a/b/out.bin");
        write_atomic_bytes(&nested, b"hello-atomic").unwrap();
        assert_eq!(fs::read(&nested).unwrap(), b"hello-atomic");

        // 2. Colliding pre-existing file/symlink at next TMP_SEQ is skipped cleanly via O_EXCL.
        let pid = std::process::id();
        let next_seq = TMP_SEQ.load(Ordering::Relaxed);
        let collider = dir.path().join(format!(".hit.bin.tmp.{pid}.{next_seq}"));
        fs::write(&collider, b"keep-me").unwrap();
        let target = dir.path().join("hit.bin");
        write_atomic_bytes(&target, b"fresh-data").unwrap();
        assert_eq!(fs::read(&target).unwrap(), b"fresh-data");
        assert_eq!(fs::read(&collider).unwrap(), b"keep-me");

        // 3. Non-AlreadyExists open error (read-only parent dir) fails fast without looping.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let ro_dir = dir.path().join("readonly");
            fs::create_dir(&ro_dir).unwrap();
            fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555)).unwrap();
            let seq_before = TMP_SEQ.load(Ordering::Relaxed);
            let err = write_atomic_bytes(&ro_dir.join("child"), b"x").unwrap_err();
            let seq_after = TMP_SEQ.load(Ordering::Relaxed);
            fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755)).unwrap();
            assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);
            assert_eq!(
                seq_after - seq_before,
                1,
                "non-AlreadyExists error must fail on first attempt without retrying"
            );
        }
    }
}
