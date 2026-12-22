//! Git helpers for PR-aware changed-file and `MODULE.bazel.lock` diffing.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::bzlmod::BzlmodDigests;
use crate::tcb::{self, CanonicalChange, CanonicalPath, ChangeKind, LockChange};

/// Creates a `git` command anchored at `workspace` with replacement objects disabled
/// (`--no-replace-objects`) so local `refs/replace/*` can never spoof immutable OIDs.
fn git_cmd(workspace: &Path) -> Command {
    let mut cmd = Command::new("git");
    cmd.current_dir(workspace).arg("--no-replace-objects");
    cmd
}

/// Validates a non-empty, non-option-shaped Git revision argument before passing it to `git`.
fn validate_git_rev_arg(rev: &str, label: &str) -> Result<()> {
    let trimmed = rev.trim();
    if trimmed.is_empty() {
        bail!("git {label} revision must not be empty");
    }
    if trimmed.starts_with('-') {
        bail!("git {label} revision `{trimmed}` must not start with `-`");
    }
    Ok(())
}

/// Returns workspace-relative paths changed between `base` and `head` (or working tree if `head` is None).
/// Uses `--no-renames`, `--ignore-submodules=none`, `-z`, and `core.quotePath=false` with
/// separate revision endpoints followed by `--` so special characters and whitespace are preserved.
pub fn changed_files(workspace: &Path, base: &str, head: Option<&str>) -> Result<Vec<String>> {
    validate_git_rev_arg(base, "base")?;
    let mut cmd = git_cmd(workspace);
    cmd.arg("-c")
        .arg("core.quotePath=false")
        .arg("diff")
        .arg("--name-only")
        .arg("--no-renames")
        .arg("--relative")
        .arg("--ignore-submodules=none")
        .arg("-z");

    if let Some(h) = head {
        validate_git_rev_arg(h, "head")?;
        cmd.arg(base).arg(h).arg("--");
    } else {
        cmd.arg(base).arg("--");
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
        files.push(s.to_owned());
    }
    Ok(files)
}

/// Reads `rel_path` at `git_ref` via `git show <ref>:<path>`.
/// Returns `Ok(None)` ONLY when `git_ref` is valid and the path genuinely does not exist at it;
/// returns `Err` on empty/option-shaped/invalid refs, corrupt repos, or other git failures.
pub fn read_file_at_ref(
    workspace: &Path,
    git_ref: &str,
    rel_path: &str,
) -> Result<Option<Vec<u8>>> {
    validate_git_rev_arg(git_ref, "show")?;
    // Prefix with `./` so Git resolves `rel_path` relative to `workspace` even when the Bazel
    // workspace lives in a subdirectory of the Git repository!
    let rel_spec = if rel_path.starts_with("./") {
        rel_path.to_string()
    } else {
        format!("./{rel_path}")
    };
    let spec = format!("{git_ref}:{rel_spec}");
    let output = git_cmd(workspace)
        .args(["show", &spec])
        .output()
        .with_context(|| format!("failed to run `git show {spec}`"))?;

    if output.status.success() {
        return Ok(Some(output.stdout));
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    // Verify whether the commit/ref itself is valid FIRST: Git emits "does not exist in" /
    // "exists on disk, but not in" even for nonexistent 40-hex SHAs!
    let ref_ok = git_cmd(workspace)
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

/// Strict `git diff --raw --no-renames --relative --ignore-submodules=none -z` reader returning
/// both canonical change records AND every changed/added/deleted submodule gitlink (`160000`) path
/// so callers can fail closed on submodule structural changes.
pub fn git_name_status_with_gitlinks(
    workspace: &Path,
    base: &str,
    head: Option<&str>,
) -> Result<(Vec<FileChange>, Vec<String>)> {
    validate_git_rev_arg(base, "base")?;
    let mut cmd = git_cmd(workspace);
    cmd.arg("-c")
        .arg("core.quotePath=false")
        .arg("diff")
        .arg("--raw")
        .arg("--no-renames")
        .arg("--relative")
        .arg("--ignore-submodules=none")
        .arg("-z");
    if let Some(h) = head {
        validate_git_rev_arg(h, "head")?;
        cmd.arg(base).arg(h).arg("--");
    } else {
        cmd.arg(base).arg("--");
    }
    let out = cmd.output().context("failed to run git diff --raw")?;
    if !out.status.success() {
        bail!(
            "git diff --raw failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        );
    }
    let mut changes = Vec::new();
    let mut gitlinks = Vec::new();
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
            bail!(
                "unexpected git diff --raw field count ({}): {meta_str:?}",
                fields.len()
            );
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
        let is_gitlink = old_mode == "160000" || new_mode == "160000";
        // Retargeting a symlink (`120000`) or updating a submodule gitlink (`160000`)
        // alters referent/package topology even when Git reports `M`; upgrade to
        // `TypeChanged` so stale drift and `mq-impact` fail closed as structural.
        if kind == FileChangeKind::Modified
            && (matches!(old_mode, "120000" | "160000")
                || matches!(new_mode, "120000" | "160000"))
        {
            kind = FileChangeKind::TypeChanged;
        }
        let path = std::str::from_utf8(path_bytes)
            .context("non-UTF8 path in git diff --raw")?
            .to_owned();
        if is_gitlink {
            gitlinks.push(path.clone());
        }
        changes.push(FileChange { kind, path });
    }

    // In working-tree mode (`head` is None), also include untracked files so newly created
    // `glob()` sources, headers, and `BUILD.bazel` files are never missed!
    if head.is_none() {
        let untracked = git_cmd(workspace)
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
    Ok((changes, gitlinks))
}

/// Strict `git diff --raw` reader (`head == ""` selects working-tree mode).
pub fn git_name_status(workspace: &Path, base: &str, head: &str) -> Result<Vec<FileChange>> {
    let head_opt = (!head.is_empty()).then_some(head);
    git_name_status_with_gitlinks(workspace, base, head_opt).map(|(changes, _)| changes)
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

/// Distinguishes a live Git worktree from a genuine non-Git directory or a broken/bare/unavailable
/// Git repository so callers fail closed on broken Git states instead of treating them as non-Git.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkspaceGitState {
    InsideWorkTree,
    NotGit,
    Unavailable(String),
}

/// Detects whether `workspace` is inside a Git worktree, genuinely outside Git, or in a broken/bare
/// Git state.
pub fn detect_git_workspace(workspace: &Path) -> WorkspaceGitState {
    let out = match git_cmd(workspace)
        .args(["rev-parse", "--is-inside-work-tree"])
        .output()
    {
        Ok(o) => o,
        Err(e) => return WorkspaceGitState::Unavailable(format!("failed to invoke git: {e}")),
    };
    if out.status.success() {
        let s = String::from_utf8_lossy(&out.stdout);
        return if s.trim() == "true" {
            WorkspaceGitState::InsideWorkTree
        } else {
            WorkspaceGitState::Unavailable("workspace is not inside a Git work tree (e.g. bare repo)".into())
        };
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    if stderr.contains("not a git repository") {
        WorkspaceGitState::NotGit
    } else {
        WorkspaceGitState::Unavailable(stderr.trim().to_string())
    }
}

/// Structured Git-relative workspace scope preventing root/nested/invalid prefix collapse.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkspaceScope {
    Root,
    Nested(String),
    NotGit,
    Invalid(String),
}

/// Kind of verified Git object accepted for revision/baseline identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GitObjectKind {
    Commit,
    Tree,
}

/// A verified, existing Git commit or tree object in the local object database.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedGitObject {
    /// Canonical lowercase full hex OID (40-hex SHA-1 or 64-hex SHA-256).
    pub oid: String,
    pub kind: GitObjectKind,
    /// Canonical lowercase full hex OID of the root tree (`== oid` when `kind == Tree`).
    pub tree_oid: String,
}

/// Returns true iff `s` is a canonical lowercase full Git hex OID (40-hex SHA-1 or 64-hex SHA-256).
/// Rejects empty strings, symbolic refs (`HEAD`, `main`), abbreviated hashes, and uppercase hex.
#[inline]
pub fn is_canonical_hex_oid(s: &str) -> bool {
    (s.len() == 40 || s.len() == 64)
        && s.bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn git_rev_parse_peeled(workspace: &Path, spec: &str) -> Option<String> {
    if spec.is_empty() || spec.starts_with('-') {
        return None;
    }
    let out = git_cmd(workspace)
        .args(["rev-parse", "--verify", "--end-of-options", spec])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    is_canonical_hex_oid(&s).then_some(s)
}

fn git_object_type(workspace: &Path, oid: &str) -> Option<String> {
    if !is_canonical_hex_oid(oid) {
        return None;
    }
    let out = git_cmd(workspace)
        .args(["cat-file", "-t", oid])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// Resolves any user-supplied Git ref/OID (`HEAD`, branch, tag, commit SHA, or tree SHA) to a
/// **verified existing** commit or tree object in the local Git ODB.
/// Rejects nonexistent 40-hex OIDs (which bare `git rev-parse --verify` accepts!).
pub fn resolve_git_object(workspace: &Path, rev: &str) -> Option<VerifiedGitObject> {
    let rev = rev.trim();
    if rev.is_empty() || rev.starts_with('-') {
        return None;
    }
    let raw_oid = git_rev_parse_peeled(workspace, &format!("{rev}^{{object}}"))?;
    match git_object_type(workspace, &raw_oid)?.as_str() {
        "commit" => {
            let tree_oid = git_rev_parse_peeled(workspace, &format!("{raw_oid}^{{tree}}"))?;
            if git_object_type(workspace, &tree_oid).as_deref() != Some("tree") {
                return None;
            }
            Some(VerifiedGitObject {
                oid: raw_oid,
                kind: GitObjectKind::Commit,
                tree_oid,
            })
        }
        "tree" => Some(VerifiedGitObject {
            oid: raw_oid.clone(),
            kind: GitObjectKind::Tree,
            tree_oid: raw_oid,
        }),
        "tag" => {
            if let Some(commit_oid) =
                git_rev_parse_peeled(workspace, &format!("{raw_oid}^{{commit}}"))
                && git_object_type(workspace, &commit_oid).as_deref() == Some("commit")
            {
                let tree_oid =
                    git_rev_parse_peeled(workspace, &format!("{commit_oid}^{{tree}}"))?;
                if git_object_type(workspace, &tree_oid).as_deref() == Some("tree") {
                    return Some(VerifiedGitObject {
                        oid: commit_oid,
                        kind: GitObjectKind::Commit,
                        tree_oid,
                    });
                }
            }
            let tree_oid = git_rev_parse_peeled(workspace, &format!("{raw_oid}^{{tree}}"))?;
            if git_object_type(workspace, &tree_oid).as_deref() != Some("tree") {
                return None;
            }
            Some(VerifiedGitObject {
                oid: tree_oid.clone(),
                kind: GitObjectKind::Tree,
                tree_oid,
            })
        }
        _ => None,
    }
}

/// Resolves a **stored** artifact identity (`TGR1` `baseline_sha` or `BDLT` `provenance.base_sha`).
/// Strictly requires a canonical immutable full hex OID matching the repository's object format
/// byte-for-byte (rejecting symbolic names like `"HEAD"`, `"main"`, 40-char abbreviations inside
/// SHA-256 repositories, or missing objects), and proves existence.
pub fn resolve_stored_git_object(workspace: &Path, stored_oid: &str) -> Option<VerifiedGitObject> {
    if !is_canonical_hex_oid(stored_oid) {
        return None;
    }
    // Verify exact full-OID equality against the repository's object format (rejects 40-char
    // abbreviations inside 64-char SHA-256 repositories!).
    let resolved_full = git_rev_parse_peeled(workspace, &format!("{stored_oid}^{{object}}"))?;
    if resolved_full != stored_oid {
        return None;
    }
    match git_object_type(workspace, stored_oid)?.as_str() {
        "commit" => {
            let tree_oid = git_rev_parse_peeled(workspace, &format!("{stored_oid}^{{tree}}"))?;
            if git_object_type(workspace, &tree_oid).as_deref() != Some("tree") {
                return None;
            }
            Some(VerifiedGitObject {
                oid: stored_oid.to_string(),
                kind: GitObjectKind::Commit,
                tree_oid,
            })
        }
        "tree" => Some(VerifiedGitObject {
            oid: stored_oid.to_string(),
            kind: GitObjectKind::Tree,
            tree_oid: stored_oid.to_string(),
        }),
        _ => None,
    }
}

/// Resolves a Git ref to its verified full hex OID (commit or tree; rejects nonexistent OIDs).
pub fn git_rev_parse(workspace: &Path, rev: &str) -> Option<String> {
    resolve_git_object(workspace, rev).map(|o| o.oid)
}

/// Resolves a Git ref to its verified root tree OID (`<rev>^{tree}`).
pub fn git_tree_sha(workspace: &Path, rev: &str) -> Option<String> {
    resolve_git_object(workspace, rev).map(|o| o.tree_oid)
}

/// Returns the structured Git-relative workspace root scope without trimming spaces or rewriting
/// literal POSIX backslashes, distinguishing `Root`, `Nested`, `NotGit`, and `Invalid`.
pub fn git_workspace_scope(workspace: &Path) -> WorkspaceScope {
    match detect_git_workspace(workspace) {
        WorkspaceGitState::NotGit => return WorkspaceScope::NotGit,
        WorkspaceGitState::Unavailable(reason) => return WorkspaceScope::Invalid(reason),
        WorkspaceGitState::InsideWorkTree => {}
    }
    let out = match git_cmd(workspace)
        .args(["rev-parse", "--show-prefix"])
        .output()
    {
        Ok(o) => o,
        Err(e) => return WorkspaceScope::Invalid(format!("failed to run git --show-prefix: {e}")),
    };
    if !out.status.success() {
        return WorkspaceScope::Invalid(
            String::from_utf8_lossy(&out.stderr).trim().to_string(),
        );
    }
    let Ok(raw) = String::from_utf8(out.stdout) else {
        return WorkspaceScope::Invalid("non-UTF8 workspace prefix".into());
    };
    // Strip ONLY Git's trailing newline (`\r\n` or `\n`) and trailing directory slash `/` —
    // never trim leading/trailing spaces or collapse POSIX backslashes!
    let no_nl = raw
        .strip_suffix("\r\n")
        .or_else(|| raw.strip_suffix('\n'))
        .unwrap_or(&raw);
    let prefix = no_nl.strip_suffix('/').unwrap_or(no_nl);
    if prefix.is_empty() {
        WorkspaceScope::Root
    } else {
        WorkspaceScope::Nested(prefix.to_string())
    }
}

/// Returns the normalized Git-relative workspace root prefix (`""` at repo root, `"mobile"` in
/// `<repo>/mobile`), or `None` outside a Git repository / on invalid UTF-8 prefix.
pub fn git_workspace_prefix(workspace: &Path) -> Option<String> {
    match git_workspace_scope(workspace) {
        WorkspaceScope::Root => Some(String::new()),
        WorkspaceScope::Nested(p) => Some(p),
        WorkspaceScope::NotGit | WorkspaceScope::Invalid(_) => None,
    }
}

/// Resolves `<git-common-dir>` as an absolute (or workspace-joined) path for worktrees and primary checkouts.
pub fn git_common_dir(workspace: &Path) -> Option<PathBuf> {
    let out = git_cmd(workspace)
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

fn git_toplevel(workspace: &Path) -> Option<PathBuf> {
    let out = git_cmd(workspace)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let raw = String::from_utf8(out.stdout).ok()?;
    let no_nl = raw
        .strip_suffix("\r\n")
        .or_else(|| raw.strip_suffix('\n'))
        .unwrap_or(&raw);
    (!no_nl.is_empty()).then(|| PathBuf::from(no_nl))
}

/// Returns true iff `workspace` is inside a complete, non-sparse, clean Git worktree with zero
/// skip-worktree or assume-unchanged index entries, zero dirty/untracked submodules, and zero
/// untracked files (ignoring only Bazel's exact root convenience symlinks `bazel-bin`, `bazel-out`,
/// `bazel-testlogs`, and `bazel-<ws_dirname>`).
/// Note: `.gitignore`d files are not checked by Git status — authoritative shared baselines should
/// be built from an isolated clean checkout (see `spec/AXIOMS.md` `AX-GIT-10`).
pub fn git_workspace_is_clean(workspace: &Path) -> bool {
    if detect_git_workspace(workspace) != WorkspaceGitState::InsideWorkTree {
        return false;
    }
    let Some(toplevel) = git_toplevel(workspace) else {
        return false;
    };
    let ws_prefix = match git_workspace_scope(workspace) {
        WorkspaceScope::Root => String::new(),
        WorkspaceScope::Nested(p) => p,
        WorkspaceScope::NotGit | WorkspaceScope::Invalid(_) => return false,
    };

    // 1. Reject sparse checkouts (`core.sparseCheckout=true`), which omit tracked packages cleanly.
    if let Ok(sparse_out) = git_cmd(&toplevel)
        .args(["config", "--bool", "core.sparseCheckout"])
        .output()
        && sparse_out.status.success()
        && String::from_utf8_lossy(&sparse_out.stdout).trim() == "true"
    {
        return false;
    }

    // 2. Scan the ENTIRE repository index with NUL-delimited `git ls-files -v -z`:
    //    only ordinary uppercase `H ` records are clean; reject skip-worktree (`S`/`s`),
    //    assume-unchanged (any lowercase flag `h`/`s`/`r`/`c`/`k`/`m`), and any unexpected tag!
    let Ok(ls_out) = git_cmd(&toplevel).args(["ls-files", "-v", "-z"]).output() else {
        return false;
    };
    if !ls_out.status.success() {
        return false;
    }
    for rec in ls_out.stdout.split(|&b| b == 0) {
        if rec.is_empty() {
            continue;
        }
        if rec.len() < 3 || rec[0] != b'H' || rec[1] != b' ' {
            return false;
        }
    }

    // 3. Check working tree + untracked + submodules with NUL-delimited porcelain output.
    let Ok(out) = git_cmd(&toplevel)
        .args([
            "-c",
            "core.quotePath=false",
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=normal",
            "--ignore-submodules=none",
        ])
        .output()
    else {
        return false;
    };
    if !out.status.success() {
        return false;
    }
    let ws_basename = workspace
        .canonicalize()
        .ok()
        .and_then(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
        .or_else(|| workspace.file_name().map(|n| n.to_string_lossy().into_owned()));
    let ws_convenience_link = ws_basename.map(|b| format!("bazel-{b}"));

    for rec in out.stdout.split(|&b| b == 0) {
        if rec.is_empty() {
            continue;
        }
        let Ok(line) = std::str::from_utf8(rec) else {
            return false;
        };
        let Some(rel_from_top) = line.strip_prefix("?? ") else {
            return false;
        };
        // Strip nested workspace prefix (if any) so we only consider direct workspace-root links.
        let rel_in_ws = if ws_prefix.is_empty() {
            rel_from_top
        } else {
            match rel_from_top.strip_prefix(&format!("{ws_prefix}/")) {
                Some(r) => r,
                None => return false,
            }
        };
        let is_known_bazel_link = matches!(
            rel_in_ws,
            "bazel-bin" | "bazel-out" | "bazel-testlogs"
        ) || ws_convenience_link.as_deref() == Some(rel_in_ws);
        if !is_known_bazel_link {
            return false;
        }
        let link_path = toplevel.join(rel_from_top);
        if !link_path
            .symlink_metadata()
            .is_ok_and(|m| m.file_type().is_symlink())
        {
            return false;
        }
    }
    true
}
