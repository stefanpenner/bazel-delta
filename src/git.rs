//! Git helpers for PR-aware changed-file and `MODULE.bazel.lock` diffing.

use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::bzlmod::BzlmodDigests;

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

/// Diffs `MODULE.bazel.lock` between `base` and `head` (or working tree if `head` is None),
/// returning the exact sorted list of added/modified/removed external repository names.
pub fn diff_bzlmod_lockfile(
    workspace: &Path,
    base: &str,
    head: Option<&str>,
) -> Result<Vec<String>> {
    let base_bytes = read_file_at_ref(workspace, base, "MODULE.bazel.lock")?;
    let head_bytes = match head {
        Some(h) => read_file_at_ref(workspace, h, "MODULE.bazel.lock")?,
        None => match fs::read(workspace.join("MODULE.bazel.lock")) {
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

    let d_base = base_bytes
        .as_deref()
        .map(BzlmodDigests::from_lockfile_bytes)
        .unwrap_or_default();
    let d_head = head_bytes
        .as_deref()
        .map(BzlmodDigests::from_lockfile_bytes)
        .unwrap_or_default();

    Ok(d_base.diff_changed_repos(&d_head))
}
