//! Git helpers for PR-aware changed-file and `MODULE.bazel.lock` diffing.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::bzlmod::BzlmodDigests;
use crate::tcb::{self, CanonicalChange, CanonicalPath, ChangeKind, LockChange};

/// Returns workspace-relative paths changed between `base` and `head` (or working tree if `head` is None).
/// Uses two-dot `base..head` with `-z` and `core.quotePath=false` so special characters and
/// whitespace are preserved losslessly.
pub fn changed_files(workspace: &Path, base: &str, head: Option<&str>) -> Result<Vec<String>> {
    let mut cmd = Command::new("git");
    cmd.current_dir(workspace)
        .arg("-c")
        .arg("core.quotePath=false")
        .arg("diff")
        .arg("--name-only")
        .arg("--relative")
        .arg("-z");

    if let Some(h) = head {
        cmd.arg(format!("{base}..{h}"));
    } else {
        cmd.arg(base);
    }

    let output = cmd.output().context("failed to run `git diff`")?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        bail!("git diff failed: {}", stderr.trim());
    }

    let mut files = Vec::new();
    for raw in output.stdout.split(|&b| b == 0) {
        if raw.is_empty() {
            continue;
        }
        let s = std::str::from_utf8(raw).context("non-UTF8 path in git diff --name-only -z")?;
        files.push(s.replace('\\', "/"));
    }
    Ok(files)
}

/// Reads `rel_path` at `git_ref` via `git show <ref>:<path>`.
/// Returns `Ok(None)` ONLY when `git_ref` is valid and the path genuinely does not exist at it;
/// returns `Err` on invalid refs, corrupt repositories, or other git failures so callers fail closed.
pub fn read_file_at_ref(
    workspace: &Path,
    git_ref: &str,
    rel_path: &str,
) -> Result<Option<Vec<u8>>> {
    // Prefix with `./` so Git resolves `rel_path` relative to `workspace` even when the Bazel
    // workspace lives in a subdirectory of the Git repository!
    let rel_spec = if rel_path.starts_with("./") {
        rel_path.to_string()
    } else {
        format!("./{rel_path}")
    };
    let spec = format!("{git_ref}:{rel_spec}");
    let output = Command::new("git")
        .current_dir(workspace)
        .args(["show", &spec])
        .output()
        .with_context(|| format!("failed to run `git show {spec}`"))?;

    if output.status.success() {
        return Ok(Some(output.stdout));
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    // Verify whether the commit/ref itself is valid FIRST: Git emits "does not exist in" /
    // "exists on disk, but not in" even for nonexistent 40-hex SHAs!
    let ref_ok = Command::new("git")
        .current_dir(workspace)
        .args(["cat-file", "-e", &format!("{git_ref}^{{tree}}")])
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !ref_ok {
        bail!(
            "git show `{spec}` failed (invalid ref `{git_ref}`): {}",
            stderr.trim()
        );
    }
    // Ref is valid; return Ok(None) only when Git confirms the path is absent in that tree.
    if stderr.contains("does not exist in") || stderr.contains("exists on disk, but not in") {
        return Ok(None);
    }
    bail!("git show `{spec}` failed: {}", stderr.trim());
}

/// Strictly diffs `MODULE.bazel.lock` between `base` and `head` (or working tree if `head` is None),
/// returning `LockChange` (`Exact(repos)` vs fail-closed `Global` on add/delete/parse-error/global-delta).
pub fn diff_bzlmod_lockfile_strict(
    workspace: &Path,
    base: &str,
    head: Option<&str>,
) -> Result<LockChange> {
    let base_bytes = read_file_at_ref(workspace, base, "MODULE.bazel.lock")?;
    let head_bytes = match head {
        Some(h) if !h.is_empty() => read_file_at_ref(workspace, h, "MODULE.bazel.lock")?,
        _ => match fs::read(workspace.join("MODULE.bazel.lock")) {
            Ok(b) => Some(b),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => {
                return Err(e).with_context(|| {
                    format!(
                        "failed to read `{}`",
                        workspace.join("MODULE.bazel.lock").display()
                    )
                });
            }
        },
    };

    match (base_bytes.as_deref(), head_bytes.as_deref()) {
        (None, None) => Ok(LockChange::Unchanged),
        (Some(_), None) | (None, Some(_)) => Ok(LockChange::Global),
        (Some(b), Some(h)) => {
            if b == h {
                return Ok(LockChange::Unchanged);
            }
            let (Ok(d_base), Ok(d_head)) = (
                BzlmodDigests::try_from_lockfile_bytes(b),
                BzlmodDigests::try_from_lockfile_bytes(h),
            ) else {
                return Ok(LockChange::Global);
            };
            match d_base.diff_changed_repos_strict(&d_head) {
                Some(repos) => Ok(LockChange::ChangedExact(repos)),
                None => Ok(LockChange::Global),
            }
        }
    }
}

/// Diffs `MODULE.bazel.lock` between `base` and `head` (or working tree if `head` is None),
/// returning the exact sorted list of added/modified/removed external repository names.
pub fn diff_bzlmod_lockfile(
    workspace: &Path,
    base: &str,
    head: Option<&str>,
) -> Result<Vec<String>> {
    match diff_bzlmod_lockfile_strict(workspace, base, head)? {
        LockChange::ChangedExact(repos) => Ok(repos),
        LockChange::Unchanged | LockChange::Global => Ok(Vec::new()),
    }
}


/// Coarse Git change kind returned by strict `git diff --name-status`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FileChangeKind {
    Modified,
    Added,
    Deleted,
    Renamed,
    TypeChanged,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileChange {
    pub kind: FileChangeKind,
    pub path: String,
}

pub fn canonicalize_file_changes(changes: &[FileChange]) -> Result<Vec<CanonicalChange>> {
    let mut out = Vec::with_capacity(changes.len());
    for ch in changes {
        let kind = match ch.kind {
            FileChangeKind::Added => ChangeKind::Added,
            FileChangeKind::Modified => ChangeKind::Modified,
            FileChangeKind::Deleted => ChangeKind::Deleted,
            FileChangeKind::TypeChanged => ChangeKind::TypeChanged,
            FileChangeKind::Renamed => {
                bail!("unexpanded Renamed status for `{}` must be split into Deleted + Added", ch.path)
            }
        };
        out.push(CanonicalChange {
            kind,
            path: CanonicalPath::parse(&ch.path)?,
        });
    }
    Ok(out)
}

/// Resolves all candidate `.tgr1`/`.skr1` files under `path` in priority order (newest first).
/// For a unified `.git/mq/cache` directory, returns EVERY baseline under `baselines/latest/*`
/// so callers can skip mismatched `flags_hash` or corrupt candidates instead of stopping at one.

pub fn git_name_status(workspace: &Path, base: &str, head: &str) -> Result<Vec<FileChange>> {
    let mut cmd = std::process::Command::new("git");
    cmd.current_dir(workspace)
        .arg("-c")
        .arg("core.quotePath=false")
        .arg("diff")
        .arg("--raw")
        .arg("--no-renames")
        .arg("--relative")
        .arg("-z");
    if head.is_empty() {
        cmd.arg(base);
    } else {
        cmd.arg(format!("{base}..{head}"));
    }
    let out = cmd.output().context("failed to run git diff --raw")?;
    if !out.status.success() {
        bail!(
            "git diff --raw failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        );
    }
    let mut changes = Vec::new();
    let mut parts = out.stdout.split(|&b| b == 0);
    while let Some(meta_bytes) = parts.next() {
        if meta_bytes.is_empty() {
            continue;
        }
        let meta_str = std::str::from_utf8(meta_bytes)
            .context("non-UTF8 metadata in git diff --raw")?;
        let Some(rest) = meta_str.strip_prefix(':') else {
            bail!("invalid git diff --raw header: {meta_str:?}");
        };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if fields.len() != 5 {
            bail!("unexpected git diff --raw field count ({}): {meta_str:?}", fields.len());
        }
        let (old_mode, new_mode, status_str) = (fields[0], fields[1], fields[4]);
        let [status_byte] = status_str.as_bytes() else {
            bail!("invalid git diff --raw status token: {status_str:?}");
        };
        let Some(path_bytes) = parts.next() else {
            bail!("truncated git diff --raw record (missing path after status)");
        };
        if path_bytes.is_empty() {
            bail!("empty path in git diff --raw record");
        }
        let mut kind = match tcb::parse_git_status_strict(Some(*status_byte))? {
            ChangeKind::Added => FileChangeKind::Added,
            ChangeKind::Modified => FileChangeKind::Modified,
            ChangeKind::Deleted => FileChangeKind::Deleted,
            ChangeKind::TypeChanged => FileChangeKind::TypeChanged,
        };
        // P0.6: Retargeting a symlink (120000 -> 120000) alters referent topology even when Git
        // reports `M`; upgrade to TypeChanged so stale drift fails closed to Bazel!
        if kind == FileChangeKind::Modified && (old_mode == "120000" || new_mode == "120000") {
            kind = FileChangeKind::TypeChanged;
        }
        let path = std::str::from_utf8(path_bytes)
            .context("non-UTF8 path in git diff --raw")?
            .to_owned();
        changes.push(FileChange { kind, path });
    }

    // In working-tree mode (`head` empty), also include untracked files so newly created
    // `glob()` sources, headers, and `BUILD.bazel` files are never missed!
    if head.is_empty() {
        let untracked = std::process::Command::new("git")
            .current_dir(workspace)
            .args([
                "-c",
                "core.quotePath=false",
                "ls-files",
                "--others",
                "--exclude-standard",
                "-z",
            ])
            .output()
            .context("failed to run git ls-files --others")?;
        if !untracked.status.success() {
            bail!(
                "git ls-files --others failed: {}",
                String::from_utf8_lossy(&untracked.stderr).trim()
            );
        }
        for path_bytes in untracked.stdout.split(|&b| b == 0) {
            if path_bytes.is_empty() {
                continue;
            }
            let path = std::str::from_utf8(path_bytes)
                .context("non-UTF8 path in git ls-files --others")?
                .to_owned();
            if !changes.iter().any(|c| c.path == path) {
                changes.push(FileChange {
                    kind: FileChangeKind::Added,
                    path,
                });
            }
        }
    }
    Ok(changes)
}

/// Computes changed external repo names between `base` and `head` from `MODULE.bazel.lock`.
/// Returns `None` (fail closed!) if the lockfile was added/deleted, failed JSON parse, or
/// changed any global/unparsed lockfile field.
pub fn changed_bzlmod_repos_between_strict(
    workspace: &Path,
    base: &str,
    head: &str,
) -> Option<Vec<String>> {
    let head_opt = (!head.is_empty()).then_some(head);
    match diff_bzlmod_lockfile_strict(workspace, base, head_opt).ok()? {
        LockChange::Unchanged => Some(Vec::new()),
        LockChange::ChangedExact(repos) => Some(repos),
        LockChange::Global => None,
    }
}

/// Backwards-compatible wrapper returning empty `Vec` on failure (prefer `_strict`).

/// Resolves a Git ref to its full 40-hex commit SHA.
pub fn git_rev_parse(workspace: &Path, rev: &str) -> Option<String> {
    if rev.is_empty() {
        return None;
    }
    let out = Command::new("git")
        .current_dir(workspace)
        .args(["rev-parse", "--verify", rev])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    (!s.is_empty()).then_some(s)
}

/// Resolves `<git-common-dir>` as an absolute (or workspace-joined) path for worktrees and primary checkouts.
pub fn git_common_dir(workspace: &Path) -> Option<PathBuf> {
    let out = Command::new("git")
        .current_dir(workspace)
        .args(["rev-parse", "--git-common-dir"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let raw = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if raw.is_empty() {
        return None;
    }
    let p = PathBuf::from(&raw);
    Some(if p.is_absolute() { p } else { workspace.join(p) })
}

/// Returns true iff `workspace` is a clean Git working tree (ignoring Bazel's own root
/// convenience symlinks like `bazel-bin`/`bazel-out`/`bazel-testlogs`/`bazel-<ws>`).
/// Returns false on non-Git dirs or Git errors (fail closed for provenance attribution).
pub fn git_workspace_is_clean(workspace: &Path) -> bool {
    let Ok(out) = Command::new("git")
        .current_dir(workspace)
        .args(["status", "--porcelain"])
        .output()
    else {
        return false;
    };
    if !out.status.success() {
        return false;
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    stdout.lines().all(|line| {
        if let Some(rel) = line.strip_prefix("?? ") {
            let trimmed = rel.trim();
            if !trimmed.contains('/') && trimmed.starts_with("bazel-") {
                let p = workspace.join(trimmed);
                if p.symlink_metadata().is_ok_and(|m| m.file_type().is_symlink()) {
                    return true;
                }
            }
        }
        false
    })
}
