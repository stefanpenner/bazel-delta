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
