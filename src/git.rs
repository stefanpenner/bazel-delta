//! Git helpers for PR-aware changed-file and `MODULE.bazel.lock` diffing.

use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::bzlmod::BzlmodDigests;
use crate::tcb::LockChange;

/// Returns workspace-relative paths changed between `base` and `head` (or working tree if `head` is None).
/// Uses two-dot `base..head` so it works reliably on shallow CI checkouts that only contain `base`..`head`.
pub fn changed_files(workspace: &Path, base: &str, head: Option<&str>) -> Result<Vec<String>> {
    let mut cmd = Command::new("git");
    cmd.current_dir(workspace)
        .arg("diff")
        .arg("--name-only")
        .arg("--relative");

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

    let stdout = String::from_utf8_lossy(&output.stdout);
    let files = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| l.replace('\\', "/"))
        .collect();
    Ok(files)
}

/// Reads `rel_path` at `git_ref` via `git show <ref>:<path>`.
/// Returns `Ok(None)` if the file did not exist at that commit.
pub fn read_file_at_ref(
    workspace: &Path,
    git_ref: &str,
    rel_path: &str,
) -> Result<Option<Vec<u8>>> {
    let spec = format!("{git_ref}:{rel_path}");
    let output = Command::new("git")
        .current_dir(workspace)
        .args(["show", &spec])
        .output()
        .with_context(|| format!("failed to run `git show {spec}`"))?;

    if output.status.success() {
        Ok(Some(output.stdout))
    } else {
        // Exit code 128 from `git show` when path does not exist at ref.
        Ok(None)
    }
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
