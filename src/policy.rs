//! Unified workspace observation, global-seed discovery, Git revision/checkout checks,
//! and build-flag fingerprinting shared across `diff`, `mq-impact`, `rdeps`,
//! `generate-hashes`, `index-skr1`, and `TGR1`.

use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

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
    /// Resolved verified OID of `base` (when `base` was provided and resolvable).
    pub base_sha: Option<String>,
    /// Resolved verified OID of `head` (when `head` was provided and resolvable).
    pub head_sha: Option<String>,
    /// Resolved verified commit OID of checked-out `HEAD` (`None` in non-Git directories).
    pub checkout_head_sha: Option<String>,
    /// Resolved verified root tree OID of checked-out `HEAD` (`None` in non-Git directories).
    pub checkout_tree_sha: Option<String>,
    /// True iff checked-out `HEAD` exists and matches `head` (or `head` is `None`, i.e., working tree).
    pub head_matches_checkout: bool,
    /// True iff checked-out `HEAD` exists and aligns with `base` (`Commit == Commit` or explicit
    /// `Tree == checkout_tree`; distinct same-tree commits remain mismatched under `AX-GIT-07`).
    pub base_matches_checkout: bool,
    /// True iff working tree is complete (non-sparse) and has no uncommitted edits (ignoring root
    /// `bazel-*` convenience symlinks).
    pub workspace_clean: bool,
}

pub use crate::git::{
    GitObjectKind, VerifiedGitObject, WorkspaceGitState, WorkspaceScope, WorktreeProbe,
    detect_git_workspace, git_common_dir, git_rev_parse, git_spawn_count, git_tree_sha,
    git_workspace_is_clean, git_workspace_is_clean_with_probe, git_workspace_prefix,
    git_workspace_scope, is_canonical_hex_oid, probe_git_worktree, reset_git_spawn_count,
    resolve_git_object, resolve_git_objects_batch, resolve_stored_git_object,
};

/// Result of matching a stored baseline/snapshot OID against a requested target revision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BaselineMatch {
    /// Verified exact match (commit==commit, or opt-in tree-addressed baseline == target tree).
    Exact { eval_base_sha: String },
    /// Both stored and target objects exist in Git ODB, but differ (drift diff required).
    Stale { stored_oid: String, target_oid: String },
    /// Stored or target identity is non-canonical, missing, or incompatible — must fail closed.
    Unavailable(String),
}

/// Matches a stored artifact OID against an ALREADY-VERIFIED target Git object.
/// Zero extra Git spawns on exact commit or exact tree hit (because `target` already proves the
/// OID's canonical format, existence in Git ODB, and object type); 1 batched `cat-file` spawn
/// only on stale or invalid stored OIDs.
pub fn resolve_baseline_match_against(
    workspace: &Path,
    stored_oid: &str,
    target: &VerifiedGitObject,
) -> BaselineMatch {
    if !is_canonical_hex_oid(stored_oid) {
        return BaselineMatch::Unavailable(format!(
            "stored baseline OID `{stored_oid}` is non-canonical or absent from Git ODB"
        ));
    }
    // Fast exact match against already-verified `target` (0 extra Git spawns!):
    // - `target.kind == Commit` proves `target.oid` exists as a Commit AND `target.tree_oid` exists as a Tree.
    // - `target.kind == Tree` proves `target.oid == target.tree_oid` exists as a Tree.
    if stored_oid == target.tree_oid {
        return BaselineMatch::Exact {
            eval_base_sha: target.tree_oid.clone(),
        };
    }
    if target.kind == GitObjectKind::Commit && stored_oid == target.oid {
        return BaselineMatch::Exact {
            eval_base_sha: target.oid.clone(),
        };
    }
    let Some(stored) = resolve_stored_git_object(workspace, stored_oid) else {
        return BaselineMatch::Unavailable(format!(
            "stored baseline OID `{stored_oid}` is non-canonical or absent from Git ODB"
        ));
    };
    match (stored.kind, target.kind) {
        (GitObjectKind::Tree, _) => {
            if stored.oid == target.tree_oid {
                BaselineMatch::Exact {
                    eval_base_sha: stored.oid,
                }
            } else {
                BaselineMatch::Stale {
                    stored_oid: stored.oid,
                    target_oid: target.tree_oid.clone(),
                }
            }
        }
        (GitObjectKind::Commit, GitObjectKind::Commit) => {
            if stored.oid == target.oid {
                BaselineMatch::Exact {
                    eval_base_sha: stored.oid,
                }
            } else {
                BaselineMatch::Stale {
                    stored_oid: stored.oid,
                    target_oid: target.oid.clone(),
                }
            }
        }
        (GitObjectKind::Commit, GitObjectKind::Tree) => BaselineMatch::Unavailable(
            "commit-addressed baseline cannot match tree-only target revision".to_string(),
        ),
    }
}

/// Single shared policy matching a stored artifact identity (`TGR1` `baseline_sha` or `BDLT` v4
/// `provenance.base_sha`) against a target Git revision.
///
/// - Rejects non-canonical/symbolic stored IDs (`"HEAD"`, `"main"`, short hashes) and missing OIDs.
/// - Opt-in tree-addressed baselines (stored Git object kind == `Tree`, written by `--tree-sha`)
///   match any target revision whose verified root tree equals `stored.oid` (even when the
///   producing ephemeral commit was evicted or squashed).
/// - Commit-addressed baselines (stored Git object kind == `Commit`) require exact commit equality
///   for `Exact` (preserving strict commit-sensitive semantics for repositories that didn't opt in).
pub fn resolve_baseline_match(
    workspace: &Path,
    stored_oid: &str,
    target_rev: &str,
) -> BaselineMatch {
    if !is_canonical_hex_oid(stored_oid) {
        return BaselineMatch::Unavailable(format!(
            "stored baseline OID `{stored_oid}` is non-canonical or absent from Git ODB"
        ));
    }
    let Some(target) = resolve_git_object(workspace, target_rev) else {
        return BaselineMatch::Unavailable(format!(
            "target revision `{target_rev}` could not be resolved in Git ODB"
        ));
    };
    resolve_baseline_match_against(workspace, stored_oid, &target)
}

/// Unified base-snapshot admission decision (single policy for both rejection and
/// deleted-glob fallback suppression).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnapshotAdmission {
    /// Complete, clean, non-partial provenance matching exact verified identity, query, and flags.
    TrustedExact,
    /// Legacy snapshot without provenance (`BDLT` v3 / JSON): usable for diff, NEVER suppresses
    /// conservative deleted-glob fallback.
    UnauthenticatedLegacy,
    /// Authenticated provenance failed identity, cleanliness, completeness, query, or flags checks.
    Rejected(String),
}

/// Evaluates whether a loaded base snapshot may be admitted for `base_ref`, `query_expr`, and
/// `flags_hash`. Rejects mismatched, dirty, partial, or stale authenticated snapshots.
pub fn admit_base_snapshot(
    workspace: &Path,
    snap: &crate::snapshot::Snapshot,
    base_ref: &str,
    query_expr: &str,
    flags_hash: &str,
) -> SnapshotAdmission {
    let Some(p) = snap.provenance.as_ref() else {
        return SnapshotAdmission::UnauthenticatedLegacy;
    };
    if p.partial_keep_going {
        return SnapshotAdmission::Rejected("snapshot was built with partial --keep_going".into());
    }
    if !p.workspace_clean {
        return SnapshotAdmission::Rejected("snapshot was built from a dirty/sparse workspace".into());
    }
    if query_expr.is_empty() || p.query_expr != query_expr {
        return SnapshotAdmission::Rejected(format!(
            "snapshot query `{}` != `{query_expr}`",
            p.query_expr
        ));
    }
    if flags_hash.is_empty() || p.flags_hash != flags_hash {
        return SnapshotAdmission::Rejected(format!(
            "snapshot flags `{}` != `{flags_hash}`",
            p.flags_hash
        ));
    }
    if p.base_sha.is_empty() || p.base_sha == "HEAD" {
        return SnapshotAdmission::Rejected("snapshot has unauthenticated base_sha".into());
    }
    match resolve_baseline_match(workspace, &p.base_sha, base_ref) {
        BaselineMatch::Exact { .. } => SnapshotAdmission::TrustedExact,
        BaselineMatch::Stale {
            stored_oid,
            target_oid,
        } => SnapshotAdmission::Rejected(format!(
            "snapshot revision `{stored_oid}` != base `{target_oid}`"
        )),
        BaselineMatch::Unavailable(reason) => SnapshotAdmission::Rejected(reason),
    }
}

/// Captures pre-query clean Git attribution OID (commit OID by default, or root tree OID when
/// `use_tree_sha` is true). Returns `None` if workspace is dirty, sparse, or non-Git.
pub fn capture_clean_attribution(workspace: &Path, use_tree_sha: bool) -> Option<String> {
    let head = resolve_git_object(workspace, "HEAD")?;
    if !git_workspace_is_clean(workspace) {
        return None;
    }
    Some(if use_tree_sha { head.tree_oid } else { head.oid })
}

/// Verifies after Bazel finishes that `HEAD` (and cleanliness/non-sparseness) stayed unchanged
/// from `pre_oid`, returning the authenticated OID or empty string (fail closed) on drift.
/// Note: detects persistent edits and HEAD moves; for authoritative shared CI publication, run in
/// an isolated clean checkout so concurrent ABA edits cannot occur.
pub fn verify_clean_attribution_stable(
    workspace: &Path,
    pre_oid: Option<&str>,
    use_tree_sha: bool,
) -> String {
    let Some(before) = pre_oid else {
        return String::new();
    };
    match capture_clean_attribution(workspace, use_tree_sha) {
        Some(after) if after == before => after,
        _ => String::new(),
    }
}

/// Observes `HEAD`, optional `base`/`head` verified OIDs, checkout alignment, and cleanliness
/// concurrently (overlapping `cat-file --batch-check` with the 3 parallel cleanliness checks!).
pub fn observe_git_revision_state_with_probe(
    workspace: &Path,
    probe: &WorktreeProbe,
    base: Option<&str>,
    head: Option<&str>,
) -> (GitRevisionState, Option<VerifiedGitObject>, Option<VerifiedGitObject>) {
    let base_arg = base.map(str::trim).filter(|s| !s.is_empty());
    let head_arg = head.map(str::trim).filter(|s| !s.is_empty());

    let (mut resolved, clean_probe) = std::thread::scope(|s| {
        let h_objs = s.spawn(|| {
            reset_git_spawn_count();
            let r = resolve_git_objects_batch(workspace, &[Some("HEAD"), base_arg, head_arg]);
            (r, git_spawn_count())
        });
        let h_clean = s.spawn(|| {
            reset_git_spawn_count();
            let c = match probe {
                WorktreeProbe::InsideWorkTree { toplevel, scope } => {
                    git_workspace_is_clean_with_probe(workspace, toplevel, scope)
                }
                _ => false,
            };
            (c, git_spawn_count())
        });
        let (r, s1) = h_objs.join().unwrap_or_else(|_| (vec![None, None, None], 0));
        let (c, s2) = h_clean.join().unwrap_or((false, 0));
        crate::git::add_git_spawns(s1 + s2);
        (r, c)
    });
    let head_obj = resolved.pop().flatten();
    let base_obj = resolved.pop().flatten();
    let checkout_obj = resolved.pop().flatten();

    let checkout_head_sha = checkout_obj.as_ref().map(|o| o.oid.clone());
    let checkout_tree_sha = checkout_obj.as_ref().map(|o| o.tree_oid.clone());
    let head_matches_checkout = match (&checkout_obj, head, &head_obj) {
        (Some(_), None, _) => true,
        (Some(ch), Some(_), Some(ho)) => match ho.kind {
            GitObjectKind::Commit => ch.oid == ho.oid,
            GitObjectKind::Tree => ch.tree_oid == ho.oid,
        },
        _ => false,
    };
    // AX-GIT-07: commit-valued base requests require exact commit alignment (distinct commits
    // sharing a tree remain mismatched); explicit tree-valued requests match checkout tree.
    let base_matches_checkout = match (&checkout_obj, &base_obj) {
        (Some(ch), Some(bo)) => match bo.kind {
            GitObjectKind::Commit => ch.oid == bo.oid,
            GitObjectKind::Tree => ch.tree_oid == bo.oid,
        },
        _ => false,
    };
    let workspace_clean = checkout_head_sha.is_some() && clean_probe;
    let state = GitRevisionState {
        base_sha: base_obj.as_ref().map(|o| o.oid.clone()),
        head_sha: head_obj.as_ref().map(|o| o.oid.clone()),
        checkout_head_sha,
        checkout_tree_sha,
        head_matches_checkout,
        base_matches_checkout,
        workspace_clean,
    };
    (state, base_obj, head_obj)
}

/// Observes `HEAD`, optional `base`/`head` verified OIDs, checkout alignment, and cleanliness.
pub fn observe_git_revision_state(
    workspace: &Path,
    base: Option<&str>,
    head: Option<&str>,
) -> GitRevisionState {
    let probe = probe_git_worktree(workspace);
    observe_git_revision_state_with_probe(workspace, &probe, base, head).0
}

/// Deterministic query/cquery flags fingerprint embedded in snapshot provenance.
pub fn snapshot_flags_fingerprint(cquery: bool, platforms: Option<&str>) -> String {
    match (cquery, platforms) {
        (true, Some(p)) => format!("cquery:{p}"),
        (true, None) => "cquery:default".to_string(),
        (false, _) => "query:default".to_string(),
    }
}

/// Optional extra analysis parameters that alter a `generate-hashes` / `diff` snapshot graph.
#[derive(Debug, Default)]
pub struct SnapshotAnalysisOptions<'a> {
    pub universe_scope: Option<&'a str>,
    pub startup_flags: &'a [String],
    pub command_flags: &'a [String],
    pub noimplicit_deps: bool,
    pub no_default_seeds: bool,
    pub include_all_targets: bool,
    pub extra_seed_paths: &'a [PathBuf],
}

fn append_workspace_scope_from(base: String, scope: &WorkspaceScope) -> String {
    match scope {
        WorkspaceScope::Root | WorkspaceScope::NotGit => base,
        WorkspaceScope::Nested(prefix) => {
            let mut h = blake3::Hasher::new();
            h.update(b"WS_SCOPE_V1\0");
            h.update(&(prefix.len() as u64).to_le_bytes());
            h.update(prefix.as_bytes());
            let hex = h.finalize().to_hex();
            format!("{base}|ws:{}", &hex.as_str()[..16])
        }
        WorkspaceScope::Invalid(reason) => {
            let mut h = blake3::Hasher::new();
            h.update(b"WS_INVALID_V1\0");
            h.update(&(reason.len() as u64).to_le_bytes());
            h.update(reason.as_bytes());
            let hex = h.finalize().to_hex();
            format!("{base}|ws_invalid:{}", &hex.as_str()[..16])
        }
    }
}

fn append_workspace_scope(base: String, workspace: &Path) -> String {
    append_workspace_scope_from(base, &git_workspace_scope(workspace))
}

/// Workspace-scoped snapshot flags fingerprint: binds non-default query/hash options and nested
/// Git workspace scope into a structured BLAKE3 tag (while keeping default root-workspace
/// fingerprints identical to `snapshot_flags_fingerprint`).
pub fn snapshot_flags_fingerprint_full(
    workspace: &Path,
    cquery: bool,
    platforms: Option<&str>,
    extra: &SnapshotAnalysisOptions<'_>,
) -> String {
    let mut fp = snapshot_flags_fingerprint(cquery, platforms);
    let semantic_cmd_flags: Vec<&String> = extra
        .command_flags
        .iter()
        .filter(|f| {
            !f.starts_with("--lockfile_mode")
                && !f.starts_with("--noshow_progress")
                && !f.starts_with("--show_progress")
                && !f.starts_with("--curses")
                && !f.starts_with("--color")
        })
        .collect();
    let has_extra = extra.universe_scope.is_some()
        || !extra.startup_flags.is_empty()
        || !semantic_cmd_flags.is_empty()
        || extra.noimplicit_deps
        || extra.no_default_seeds
        || extra.include_all_targets
        || !extra.extra_seed_paths.is_empty();
    if has_extra {
        let mut h = blake3::Hasher::new();
        h.update(b"SNAP_OPTS_V1\0");
        let u = extra.universe_scope.unwrap_or("");
        h.update(&(u.len() as u64).to_le_bytes());
        h.update(u.as_bytes());
        h.update(&(extra.startup_flags.len() as u64).to_le_bytes());
        for f in extra.startup_flags {
            h.update(&(f.len() as u64).to_le_bytes());
            h.update(f.as_bytes());
        }
        h.update(&(semantic_cmd_flags.len() as u64).to_le_bytes());
        for f in semantic_cmd_flags {
            h.update(&(f.len() as u64).to_le_bytes());
            h.update(f.as_bytes());
        }
        h.update(&[
            u8::from(extra.noimplicit_deps),
            u8::from(extra.no_default_seeds),
            u8::from(extra.include_all_targets),
        ]);
        h.update(&(extra.extra_seed_paths.len() as u64).to_le_bytes());
        for p in extra.extra_seed_paths {
            let s = p.to_string_lossy();
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
        let hex = h.finalize().to_hex();
        fp = format!("{fp}|opts:{}", &hex.as_str()[..16]);
    }
    append_workspace_scope(fp, workspace)
}

/// Workspace-scoped snapshot flags fingerprint for default options (`diff`).
pub fn snapshot_flags_fingerprint_for_workspace(
    workspace: &Path,
    cquery: bool,
    platforms: Option<&str>,
) -> String {
    snapshot_flags_fingerprint_full(
        workspace,
        cquery,
        platforms,
        &SnapshotAnalysisOptions::default(),
    )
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
        let hex = h.finalize().to_hex();
        format!("args:{}", &hex.as_str()[..16])
    } else {
        flags_hash.to_string()
    }
}

/// Workspace-scoped `index-skr1` flags fingerprint: binds nested Git workspace scope via a
/// structured BLAKE3 tag (leaving root workspaces identical to `index_flags_fingerprint`).
pub fn index_flags_fingerprint_for_workspace(
    workspace: &Path,
    flags_hash: &str,
    bazel_args: &[String],
) -> String {
    let base = index_flags_fingerprint(flags_hash, bazel_args);
    append_workspace_scope(base, workspace)
}

/// Single shared consumer policy for deriving the expected `TGR1` `flags_hash` from an
/// already-probed `WorkspaceScope` (zero extra Git spawns!).
pub fn resolve_expected_index_flags_with_scope(
    scope: &WorkspaceScope,
    cli_flags_hash: Option<String>,
    env_flags_hash: Option<String>,
    platforms: Option<&str>,
) -> Option<String> {
    let raw = cli_flags_hash
        .filter(|s| !s.trim().is_empty())
        .or_else(|| env_flags_hash.filter(|s| !s.trim().is_empty()))
        .or_else(|| platforms.map(str::to_string));
    let needs_scope = matches!(scope, WorkspaceScope::Nested(_) | WorkspaceScope::Invalid(_));
    match raw {
        Some(f) if f.contains("|ws:") || f.contains("|ws_invalid:") => Some(f),
        Some(f) => Some(append_workspace_scope_from(
            index_flags_fingerprint(&f, &[]),
            scope,
        )),
        None if needs_scope => Some(append_workspace_scope_from("default".to_string(), scope)),
        None => None,
    }
}

/// Single shared consumer policy for deriving the expected `TGR1` `flags_hash` in `diff` and
/// `mq-impact`, avoiding duplicated scoping branches across CLI subcommands.
pub fn resolve_expected_index_flags(
    workspace: &Path,
    cli_flags_hash: Option<String>,
    env_flags_hash: Option<String>,
    platforms: Option<&str>,
) -> Option<String> {
    resolve_expected_index_flags_with_scope(
        &git_workspace_scope(workspace),
        cli_flags_hash,
        env_flags_hash,
        platforms,
    )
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
