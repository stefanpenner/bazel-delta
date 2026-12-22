//! Unified workspace observation, global-seed discovery, Git revision/checkout checks,
//! and build-flag fingerprinting shared across `diff`, `mq-impact`, `rdeps`,
//! `generate-hashes`, `index-skr1`, and `TGR1`.

use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

/// Discovered global invalidation seeds and `MODULE.bazel` referenced files for a workspace.
#[derive(Debug, Clone, Default)]
pub struct WorkspaceSeeds {
    /// Sorted, deduplicated workspace-relative global seed paths (`PathBuf`s).
    pub paths: Vec<PathBuf>,
    /// Same global seed paths normalized to POSIX `/` strings for TCB glob matching.
    pub posix_paths: Vec<String>,
    /// Workspace-relative paths referenced via `//pkg:file` literals in `MODULE.bazel`
    /// (and transitive `.MODULE.bazel` includes).
    pub module_ref_paths: HashSet<String>,
}

/// Discovers default Bazel 8/9 global seed files present in `workspace_path`, recursively
/// following `import`/`try-import` directives inside `.bazelrc` and `//pkg:file` references
/// inside `MODULE.bazel` (and included `*.MODULE.bazel` segments).
///
/// Note: `MODULE.bazel.lock` is handled granularly per-repo by `BzlmodDigests` / `LockChange`.
pub fn discover_global_seeds(workspace_path: &Path) -> WorkspaceSeeds {
    const CANDIDATES: &[&str] = &[
        "MODULE.bazel",
        "REPO.bazel",
        "WORKSPACE",
        "WORKSPACE.bazel",
        "WORKSPACE.bzlmod",
        ".bazelversion",
        ".bazelrc",
        ".bazelignore",
    ];
    let mut paths = Vec::new();
    for rel in CANDIDATES {
        let rel_path = PathBuf::from(rel);
        if workspace_path.join(&rel_path).is_file() {
            paths.push(rel_path);
        }
    }
    collect_imported_bazelrc(workspace_path, Path::new(".bazelrc"), &mut paths);
    let mut module_ref_paths = HashSet::new();
    collect_module_bazel_includes(
        workspace_path,
        Path::new("MODULE.bazel"),
        &mut paths,
        &mut module_ref_paths,
    );
    paths.sort();
    paths.dedup();
    let posix_paths = paths
        .iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();
    WorkspaceSeeds {
        paths,
        posix_paths,
        module_ref_paths,
    }
}

fn collect_module_bazel_includes(
    workspace_path: &Path,
    rel_mod: &Path,
    out: &mut Vec<PathBuf>,
    module_refs: &mut HashSet<String>,
) {
    let mut visited = HashSet::new();
    visited.insert(rel_mod.to_path_buf());
    collect_module_bazel_includes_inner(workspace_path, rel_mod, &mut visited, out, module_refs);
}

fn collect_module_bazel_includes_inner(
    workspace_path: &Path,
    rel_mod: &Path,
    visited: &mut HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
    module_refs: &mut HashSet<String>,
) {
    let full = workspace_path.join(rel_mod);
    let Ok(raw) = std::fs::read_to_string(&full) else {
        return;
    };
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        // Skip Starlark `#` line comments so apostrophes (e.g. `# don't`) never swallow later strings.
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'"' || b == b'\'' {
            let quote = b;
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() {
                if bytes[j] == b'\\' && j + 1 < bytes.len() {
                    j += 2;
                    continue;
                }
                if bytes[j] == quote || bytes[j] == b'\n' {
                    break;
                }
                j += 1;
            }
            if j < bytes.len() && bytes[j] == quote {
                let lit = &raw[start..j];
                if let Some(rest) = lit.strip_prefix("//")
                    && let Some((pkg, target)) = rest.split_once(':')
                    && !target.is_empty()
                    && !pkg.contains('*')
                    && !target.contains('*')
                {
                    let file_path = if pkg.is_empty() {
                        target.to_string()
                    } else {
                        format!("{pkg}/{target}")
                    };
                    let norm = file_path.replace('\\', "/");
                    let next_rel = PathBuf::from(&norm);
                    if !next_rel
                        .components()
                        .any(|c| matches!(c, Component::ParentDir | Component::RootDir))
                    {
                        module_refs.insert(norm);
                        if !out.contains(&next_rel) {
                            out.push(next_rel.clone());
                        }
                        if visited.insert(next_rel.clone())
                            && next_rel.to_string_lossy().ends_with(".MODULE.bazel")
                            && workspace_path.join(&next_rel).is_file()
                        {
                            collect_module_bazel_includes_inner(
                                workspace_path,
                                &next_rel,
                                visited,
                                out,
                                module_refs,
                            );
                        }
                    }
                }
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }
}

fn strip_bazelrc_comment(s: &str) -> &str {
    let mut in_quote: Option<u8> = None;
    for (i, &b) in s.as_bytes().iter().enumerate() {
        match in_quote {
            Some(q) if b == q => in_quote = None,
            Some(_) => {}
            None if b == b'"' || b == b'\'' => in_quote = Some(b),
            None if b == b'#' => return &s[..i],
            None => {}
        }
    }
    s
}

fn collect_imported_bazelrc(workspace_path: &Path, rel_rc: &Path, out: &mut Vec<PathBuf>) {
    let mut visited = HashSet::new();
    visited.insert(rel_rc.to_path_buf());
    collect_imported_bazelrc_inner(workspace_path, rel_rc, &mut visited, out);
}

fn collect_imported_bazelrc_inner(
    workspace_path: &Path,
    rel_rc: &Path,
    visited: &mut HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) {
    let full = workspace_path.join(rel_rc);
    let Ok(contents) = std::fs::read_to_string(&full) else {
        return;
    };
    for line in contents.lines() {
        let trimmed = strip_bazelrc_comment(line).trim();
        if trimmed.is_empty() {
            continue;
        }
        let Some((directive, rest)) = trimmed.split_once(char::is_whitespace) else {
            continue;
        };
        if directive != "import" && directive != "try-import" {
            continue;
        }
        let raw_target = rest.trim().trim_matches('"').trim_matches('\'');
        let target = raw_target
            .strip_prefix("%workspace%/")
            .unwrap_or(raw_target)
            .trim_start_matches("./");
        if target.is_empty() || target.starts_with('/') || target.starts_with('\\') {
            continue;
        }
        let next_rel = PathBuf::from(target.replace('\\', "/"));
        if next_rel
            .components()
            .any(|c| matches!(c, Component::ParentDir | Component::RootDir))
        {
            continue;
        }
        // Always include referenced `import`/`try-import` paths in global seeds even when absent
        // on disk at `base_sha` or `HEAD`, so adding/deleting a `try-import` `.bazelrc` always
        // triggers root-global invalidation (N23).
        if !out.contains(&next_rel) {
            out.push(next_rel.clone());
        }
        if visited.insert(next_rel.clone()) && workspace_path.join(&next_rel).is_file() {
            collect_imported_bazelrc_inner(workspace_path, &next_rel, visited, out);
        }
    }
}

/// Unified observation of a Git workspace's revision and checkout state.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GitRevisionState {
    /// Resolved commit SHA of `base` (when `base` was provided and resolvable).
    pub base_sha: Option<String>,
    /// Resolved commit SHA of `head` (when `head` was provided and resolvable).
    pub head_sha: Option<String>,
    /// Resolved commit SHA of checked-out `HEAD` (`None` in non-Git directories).
    pub checkout_head_sha: Option<String>,
    /// True iff checked-out `HEAD` exists and matches `head` (or `head` is `None`, i.e., working tree).
    pub head_matches_checkout: bool,
    /// True iff checked-out `HEAD` exists and matches `base` (fail-closed `mq-impact` guard).
    pub base_matches_checkout: bool,
    /// True iff working tree has no uncommitted edits (ignoring root `bazel-*` convenience symlinks).
    pub workspace_clean: bool,
}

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

/// Observes `HEAD`, optional `base`/`head` commit SHAs, checkout alignment, and tree cleanliness.
pub fn observe_git_revision_state(
    workspace: &Path,
    base: Option<&str>,
    head: Option<&str>,
) -> GitRevisionState {
    let checkout_head_sha = git_rev_parse(workspace, "HEAD");
    let resolve_opt = |r: Option<&str>| -> Option<String> {
        let rev = r?.trim();
        if rev.is_empty() {
            return None;
        }
        if rev == "HEAD" {
            return checkout_head_sha.clone();
        }
        git_rev_parse(workspace, rev)
    };
    let base_sha = resolve_opt(base);
    let head_sha = resolve_opt(head);
    let head_matches_checkout = match (&checkout_head_sha, head) {
        (Some(_), None) => true,
        (Some(ch), Some(_)) => head_sha.as_deref() == Some(ch.as_str()),
        (None, _) => false,
    };
    let base_matches_checkout = match (&checkout_head_sha, &base_sha) {
        (Some(ch), Some(bs)) => ch == bs,
        _ => false,
    };
    let workspace_clean = checkout_head_sha.is_some() && git_workspace_is_clean(workspace);
    GitRevisionState {
        base_sha,
        head_sha,
        checkout_head_sha,
        head_matches_checkout,
        base_matches_checkout,
        workspace_clean,
    }
}

/// Deterministic query/cquery flags fingerprint embedded in snapshot provenance.
pub fn snapshot_flags_fingerprint(cquery: bool, platforms: Option<&str>) -> String {
    match (cquery, platforms) {
        (true, Some(p)) => format!("cquery:{p}"),
        (true, None) => "cquery:default".to_string(),
        (false, _) => "query:default".to_string(),
    }
}

/// Deterministic `index-skr1` flags fingerprint: preserves explicit `--flags-hash`, or derives
/// an ordered BLAKE3 fingerprint from config-affecting `--bazel-arg` flags when left `"default"`.
pub fn index_flags_fingerprint(flags_hash: &str, bazel_args: &[String]) -> String {
    let config_bazel_args: Vec<&String> = bazel_args
        .iter()
        .filter(|f| {
            !f.starts_with("--lockfile_mode")
                && !f.starts_with("--noshow_progress")
                && !f.starts_with("--show_progress")
                && !f.starts_with("--curses")
                && !f.starts_with("--color")
        })
        .collect();
    if flags_hash == "default" && !config_bazel_args.is_empty() {
        let mut h = blake3::Hasher::new();
        h.update(b"BAZEL_ARGS\0");
        for a in &config_bazel_args {
            h.update(&(a.len() as u64).to_le_bytes());
            h.update(a.as_bytes());
        }
        let hex = crate::hasher::hex_encode(h.finalize().as_bytes());
        format!("args:{}", &hex[..16])
    } else {
        flags_hash.to_string()
    }
}

/// Returns true iff `q` is provably an additive union (`+`) of positive target patterns
/// that includes the full main-repo universe (`//...`, `//...:*`, or `//...:all`).
pub fn is_workspace_complete_query(q: &str) -> bool {
    let q = q.trim();
    if q.is_empty() {
        return false;
    }
    let mut has_all = false;
    for raw_term in q.split('+') {
        let term = raw_term.trim();
        if term.is_empty()
            || term.chars().any(char::is_whitespace)
            || term.starts_with('-')
            || term.contains("-//")
            || term.contains("-@")
            || term.contains('^')
            || term.contains('(')
            || term.contains(')')
            || term.contains('\'')
            || term.contains('"')
            || (!term.starts_with("//") && !term.starts_with('@'))
        {
            return false;
        }
        if matches!(term, "//..." | "//...:*" | "//...:all") {
            has_all = true;
        }
    }
    has_all
}

/// Extracts explicit non-wildcard `test_suite` / target labels from an `mq-impact` universe list
/// (e.g. `["//...", "//rbe:verify_matrix"]` -> `["//rbe:verify_matrix"]`).
pub fn extract_explicit_universe_suites(universe: &[String]) -> Vec<String> {
    universe
        .iter()
        .map(|u| u.trim())
        .filter(|u| {
            u.starts_with("//")
                && *u != "//..."
                && *u != "//...:*"
                && !u.ends_with("/...")
                && !u.ends_with(":all")
                && !u.ends_with(":*")
        })
        .map(ToOwned::to_owned)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn policy_helpers_fingerprints_queries_and_suites() {
        assert_eq!(snapshot_flags_fingerprint(false, None), "query:default");
        assert_eq!(snapshot_flags_fingerprint(true, None), "cquery:default");
        assert_eq!(
            snapshot_flags_fingerprint(true, Some("//:linux_x86_64")),
            "cquery://:linux_x86_64"
        );

        assert_eq!(
            index_flags_fingerprint("default", &["--lockfile_mode=off".into()]),
            "default"
        );
        let fp1 = index_flags_fingerprint("default", &["--config=rbe".into(), "--copt=-O2".into()]);
        let fp2 = index_flags_fingerprint("default", &["--copt=-O2".into(), "--config=rbe".into()]);
        assert!(fp1.starts_with("args:"));
        assert_ne!(fp1, fp2, "flag order must affect derived fingerprint");
        assert_eq!(
            index_flags_fingerprint("explicit-cfg", &["--config=rbe".into()]),
            "explicit-cfg"
        );

        assert!(is_workspace_complete_query("//..."));
        assert!(is_workspace_complete_query("//... + //rbe:verify_matrix"));
        assert!(!is_workspace_complete_query("//... + //foo-//bar"));
        assert!(!is_workspace_complete_query("//pkg/..."));

        assert_eq!(
            extract_explicit_universe_suites(&[
                "//...".into(),
                "//pkg/...".into(),
                "//pkg:all".into(),
                "//pkg:*".into(),
                "//rbe:verify_matrix".into(),
            ]),
            vec!["//rbe:verify_matrix".to_string()]
        );
    }

    #[test]
    fn discover_global_seeds_and_observe_git_state() {
        let tmp = tempfile::tempdir().unwrap();
        let ws = tmp.path();
        std::fs::create_dir_all(ws.join("deps")).unwrap();
        std::fs::write(
            ws.join("MODULE.bazel"),
            "# don't break on apostrophe\ninclude(\"//deps:extra.MODULE.bazel\")\n",
        )
        .unwrap();
        std::fs::write(
            ws.join("deps/extra.MODULE.bazel"),
            "crate.from_cargo(manifests = [\"//deps:Cargo.toml\"])\n",
        )
        .unwrap();
        std::fs::write(ws.join(".bazelrc"), "try-import %workspace%/ci.bazelrc # comment\n").unwrap();

        let seeds = discover_global_seeds(ws);
        assert!(seeds.posix_paths.contains(&"MODULE.bazel".to_string()));
        assert!(seeds.posix_paths.contains(&"deps/extra.MODULE.bazel".to_string()));
        assert!(seeds.posix_paths.contains(&"deps/Cargo.toml".to_string()));
        assert!(seeds.posix_paths.contains(&"ci.bazelrc".to_string()));
        assert!(seeds.module_ref_paths.contains("deps/extra.MODULE.bazel"));
        assert!(seeds.module_ref_paths.contains("deps/Cargo.toml"));

        // Non-Git workspace fails closed cleanly.
        let non_git = observe_git_revision_state(ws, Some("HEAD"), Some("HEAD"));
        assert!(non_git.checkout_head_sha.is_none());
        assert!(!non_git.workspace_clean);
        assert!(!non_git.head_matches_checkout);
        assert!(!non_git.base_matches_checkout);
    }
}
