//! Git helpers for PR-aware changed-file and `MODULE.bazel.lock` diffing.

use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::bzlmod::BzlmodDigests;
use crate::tcb::LockChange;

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
