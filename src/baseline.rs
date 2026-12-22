//! Baseline cache discovery, `ReverseIndex` loader, and atomic `TGR1`/`SKR1` publication.

use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail};

use crate::git::FileChange;
use crate::skr1::{
    SKR1_MAGIC, SKR1_VERSION, Skr1EvalOptions, Skr1EvalOutcome, Skr1Index, evaluate_diff_tgr1,
};
use crate::tgr1::{
    TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE, TGR1_MAGIC, TGR1_VERSION, Tgr1Index,
};

const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];
static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub fn resolve_all_skr1_paths(path: &Path) -> Vec<PathBuf> {
    if path.is_file() {
        return vec![path.to_path_buf()];
    }
    let mut out = Vec::new();
    if path.is_dir() {
        // 1. Direct `<baseline_dir>/rdeps.{tgr1,skr1}`
        for name in ["rdeps.tgr1", "rdeps.tgr1.zst", "rdeps.skr1", "rdeps.skr1.zst"] {
            let cand = path.join(name);
            if cand.is_file() {
                out.push(cand);
            }
        }
        // 2. Unified `.git/mq/cache/baselines/latest/<key>/rdeps.{tgr1,skr1}` (all keys, newest first)
        let latest_dir = path.join("baselines").join("latest");
        if let Ok(entries) = fs::read_dir(&latest_dir) {
            let mut found: Vec<(SystemTime, PathBuf)> = Vec::new();
            for entry in entries.flatten() {
                // Ignore transient dotfile temp symlinks (`.link.*`, `.*.tmp.*`) created during atomic publish!
                if entry.file_name().to_string_lossy().starts_with('.') {
                    continue;
                }
                // Resolve the `latest/<key>` symlink to the immutable `baselines/<manifest_id>`
                // directory ONCE so concurrent symlink flips between `rdeps.skr1` and
                // `rdeps.skr1.zst` can never cause a TOCTOU `ENOENT`!
                let resolved_dir = fs::canonicalize(entry.path()).unwrap_or_else(|_| entry.path());
                for name in ["rdeps.tgr1", "rdeps.tgr1.zst", "rdeps.skr1", "rdeps.skr1.zst"] {
                    let cand = resolved_dir.join(name);
                    if cand.is_file() {
                        let mtime = fs::metadata(&cand)
                            .and_then(|m| m.modified())
                            .unwrap_or(UNIX_EPOCH);
                        found.push((mtime, cand));
                    }
                }
            }
            found.sort_by(|a, b| b.0.cmp(&a.0));
            for (_, p) in found {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
        }
    }
    out
}

/// Resolves either a direct `.skr1`/`.skr1.zst` file OR a unified `.git/mq/cache` directory
/// (`baselines/latest/*/rdeps.skr1` or legacy `v5/rdeps/*.skr1`).
pub fn resolve_skr1_path(path: &Path) -> Result<PathBuf> {
    resolve_all_skr1_paths(path)
        .into_iter()
        .next()
        .ok_or_else(|| anyhow::anyhow!("no SKR1 index found at {}", path.display()))
}

/// Publishes `rdeps.skr1` + `manifest.json` atomically into `.git/mq/cache/baselines/<id>/`
/// and updates the `baselines/latest/<branch>-<flags_hash>` symlink.
pub fn publish_baseline_skr1(
    cache_root: &Path,
    branch: &str,
    index: &Skr1Index,
    compress: bool,
) -> Result<PathBuf> {
    let baselines_dir = cache_root.join("baselines");
    let latest_dir = baselines_dir.join("latest");
    let tmp_dir = cache_root.join("tmp");
    fs::create_dir_all(&baselines_dir)?;
    fs::create_dir_all(&latest_dir)?;
    fs::create_dir_all(&tmp_dir)?;

    let safe_flags = if index.flags_hash.is_empty() {
        "default".to_string()
    } else {
        index
            .flags_hash
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .take(16)
            .collect()
    };
    let short_sha: String = index.baseline_sha.chars().take(12).collect();
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let manifest_id = format!(
        "{}-{}-{}-{}-{}",
        if short_sha.is_empty() {
            "head"
        } else {
            &short_sha
        },
        safe_flags,
        index.created_at_secs,
        std::process::id(),
        seq,
    );

    let stage_dir = tmp_dir.join(format!("{manifest_id}.stage"));
    fs::create_dir_all(&stage_dir)?;
    let filename = if compress {
        "rdeps.skr1.zst"
    } else {
        "rdeps.skr1"
    };
    let staged_skr1 = stage_dir.join(filename);
    index.write_atomic(&staged_skr1, compress)?;

    let manifest = serde_json::json!({
        "format": "SKR1",
        "version": SKR1_VERSION,
        "manifest_id": manifest_id,
        "branch": branch,
        "baseline_sha": index.baseline_sha,
        "flags_hash": index.flags_hash,
        "created_at_secs": index.created_at_secs,
        "rdeps_file": filename,
        "targets": index.targets.len(),
        "actions": index.actions.len(),
        "artifacts": index.artifacts.len(),
        "packages": index.packages.len(),
    });
    {
        let mut mf = File::create(stage_dir.join("manifest.json"))?;
        mf.write_all(serde_json::to_string_pretty(&manifest)?.as_bytes())?;
        mf.sync_all()?;
    }

    let final_dir = baselines_dir.join(&manifest_id);
    // Immutable per-publish directory: never delete a live directory in place before rename!
    fs::rename(&stage_dir, &final_dir)?;

    // Atomic symlink flip in `baselines/latest/<branch>-<flags>`.
    let safe_branch: String = branch
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' })
        .collect();
    let link_name = format!("{safe_branch}-{safe_flags}");
    let link_path = latest_dir.join(&link_name);
    let tmp_link = latest_dir.join(format!(".{link_name}.tmp.{}.{seq}", std::process::id()));
    let _ = fs::remove_file(&tmp_link);
    #[cfg(unix)]
    std::os::unix::fs::symlink(format!("../{manifest_id}"), &tmp_link)?;
    #[cfg(not(unix))]
    fs::write(&tmp_link, format!("../{manifest_id}"))?;
    fs::rename(&tmp_link, &link_path)?;

    Ok(final_dir.join(filename))
}

/// Original wire format detected when loading a reverse index from disk/bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]

pub enum IndexWireFormat {
    Tgr1,
    Skr1,
}

/// Unified reverse-index loader: decodes `TGR1` v1 directly and auto-converts legacy `SKR1` v2
/// into `Tgr1Index` via `Tgr1Index::from_skr1(&skr1)` at load time so all runtime evaluation
/// executes on the single `Tgr1Index` engine.
#[derive(Debug, Clone)]
pub struct ReverseIndex {
    pub index: Tgr1Index,
    pub source_format: IndexWireFormat,
}

impl ReverseIndex {
    pub fn from_bytes(raw: &[u8]) -> Result<Self> {
        let mut head = [0u8; 4];
        let magic: &[u8] = if raw.len() >= 4 && raw[..4] == ZSTD_MAGIC {
            let mut dec = zstd::Decoder::new(raw).context("failed to init zstd decoder")?;
            let n = dec.read(&mut head).context("failed to peek zstd magic")?;
            &head[..n]
        } else if raw.len() >= 4 {
            &raw[..4]
        } else {
            bail!("reverse index truncated ({} bytes)", raw.len());
        };
        if magic == TGR1_MAGIC {
            Ok(Self {
                index: Tgr1Index::from_bytes(raw)?,
                source_format: IndexWireFormat::Tgr1,
            })
        } else if magic == SKR1_MAGIC {
            let skr1 = Skr1Index::from_bytes(raw)?;
            Ok(Self {
                index: Tgr1Index::from_skr1(&skr1),
                source_format: IndexWireFormat::Skr1,
            })
        } else {
            bail!("unrecognized reverse index magic: {magic:?}");
        }
    }

    pub fn read_from_path(path: &Path) -> Result<Self> {
        let resolved = resolve_skr1_path(path)?;
        let bytes = fs::read(&resolved)
            .with_context(|| format!("failed to read reverse index at {}", resolved.display()))?;
        Self::from_bytes(&bytes)
            .with_context(|| format!("failed to decode reverse index at {}", resolved.display()))
    }

    pub fn format_name(&self) -> &'static str {
        match self.source_format {
            IndexWireFormat::Tgr1 => "TGR1",
            IndexWireFormat::Skr1 => "SKR1",
        }
    }

    pub fn as_tgr1(&self) -> &Tgr1Index {
        &self.index
    }

    pub fn baseline_sha(&self) -> &str {
        &self.index.baseline_sha
    }

    pub fn flags_hash(&self) -> &str {
        &self.index.flags_hash
    }

    pub fn has_workspace_complete(&self) -> bool {
        (self.index.feature_flags & TGR1_FEAT_WORKSPACE_COMPLETE) != 0
    }

    pub fn has_target_meta(&self) -> bool {
        (self.index.feature_flags & TGR1_FEAT_TARGET_META) != 0
    }

    pub fn evaluate_diff(
        &self,
        base_sha: &str,
        pr_flags_hash: &str,
        drift_changes: &[FileChange],
        pr_changes: &[FileChange],
        changed_ext_repos: &[String],
        opts: &Skr1EvalOptions,
    ) -> Skr1EvalOutcome {
        evaluate_diff_tgr1(
            &self.index,
            base_sha,
            pr_flags_hash,
            drift_changes,
            pr_changes,
            changed_ext_repos,
            opts,
        )
    }

}


impl Skr1Index {
    /// Reads a `.skr1` or `.skr1.zst` file (or resolves a `.git/mq/cache/` directory to its
    /// `baselines/latest/.../rdeps.skr1` automatically).
    pub fn read_from_path(path: &Path) -> Result<Self> {
        let resolved = resolve_skr1_path(path)?;
        let raw = fs::read(&resolved)
            .with_context(|| format!("failed to open SKR1 at {}", resolved.display()))?;
        Self::from_bytes(&raw)
    }
}

pub fn write_tgr1_atomic(index: &Tgr1Index, path: &Path, compress: bool) -> Result<()> {
    let bytes = index.to_bytes();
    let use_zst = compress || path.extension().is_some_and(|e| e == "zst");
    crate::fs_atomic::write_atomic_with(path, 256 * 1024, |w| {
        if use_zst {
            let mut enc = zstd::Encoder::new(w, 3)?;
            enc.write_all(&bytes)?;
            enc.finish()?;
        } else {
            w.write_all(&bytes)?;
        }
        Ok(())
    })
    .with_context(|| format!("failed to write TGR1 to {}", path.display()))
}

/// Publishes a `TGR1` baseline (`rdeps.skr1` carrying `TGR1` magic + `manifest.json`) atomically
/// into `.git/mq/cache/baselines/<id>/` and flips `baselines/latest/<branch>-<flags>`.
pub fn publish_baseline_tgr1(
    cache_root: &Path,
    branch: &str,
    index: &Tgr1Index,
    compress: bool,
) -> Result<PathBuf> {
    let baselines_dir = cache_root.join("baselines");
    let latest_dir = baselines_dir.join("latest");
    let tmp_dir = cache_root.join("tmp");
    fs::create_dir_all(&baselines_dir)?;
    fs::create_dir_all(&latest_dir)?;
    fs::create_dir_all(&tmp_dir)?;

    let safe_flags = if index.flags_hash.is_empty() {
        "default".to_string()
    } else {
        index
            .flags_hash
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .take(16)
            .collect()
    };
    let short_sha: String = index.baseline_sha.chars().take(12).collect();
    let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let manifest_id = format!(
        "{}-{}-{}-{}-{}",
        if short_sha.is_empty() {
            "head"
        } else {
            &short_sha
        },
        safe_flags,
        index.created_at_secs,
        std::process::id(),
        seq,
    );

    let stage_dir = tmp_dir.join(format!("{manifest_id}.stage"));
    fs::create_dir_all(&stage_dir)?;
    let filename = if compress {
        "rdeps.skr1.zst"
    } else {
        "rdeps.skr1"
    };
    let staged = stage_dir.join(filename);
    write_tgr1_atomic(index, &staged, compress)?;

    let manifest = serde_json::json!({
        "format": "TGR1",
        "version": TGR1_VERSION,
        "manifest_id": manifest_id,
        "branch": branch,
        "baseline_sha": index.baseline_sha,
        "flags_hash": index.flags_hash,
        "created_at_secs": index.created_at_secs,
        "rdeps_file": filename,
        "targets": index.targets.len(),
        "edges": index.target_rdeps.edges.len(),
        "files": index.file_paths.len(),
        "packages": index.packages.len(),
    });
    {
        let mut mf = File::create(stage_dir.join("manifest.json"))?;
        mf.write_all(serde_json::to_string_pretty(&manifest)?.as_bytes())?;
        mf.sync_all()?;
    }

    let final_dir = baselines_dir.join(&manifest_id);
    fs::rename(&stage_dir, &final_dir)?;

    let safe_branch: String = branch
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' })
        .collect();
    let latest_link = latest_dir.join(format!("{safe_branch}-{safe_flags}"));
    let tmp_link = latest_dir.join(format!(".link.{}.{seq}", std::process::id()));
    let _ = fs::remove_file(&tmp_link);
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(Path::new("..").join(&manifest_id), &tmp_link)?;
        fs::rename(&tmp_link, &latest_link)?;
    }
    #[cfg(not(unix))]
    {
        let _ = fs::remove_dir_all(&latest_link);
        fs::create_dir_all(&latest_link)?;
        fs::copy(final_dir.join(filename), latest_link.join(filename))?;
        fs::copy(final_dir.join("manifest.json"), latest_link.join("manifest.json"))?;
    }
    Ok(final_dir.join(filename))
}
