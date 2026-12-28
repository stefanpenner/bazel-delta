//! Unified workspace observation, global-seed discovery, Git revision/checkout checks,
//! and build-flag fingerprinting shared across `diff`, `mq-impact`, `rdeps`,
//! `generate-hashes`, `index-skr1`, and `TGR1`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::ffi::OsString;
use std::fs::FileType;
use std::iter::Peekable;
use std::path::{Component, Path, PathBuf};
use std::str::CharIndices;

use crate::graph::collect_symlink_aliases;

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
    /// Workspace-relative files recorded in `MODULE.bazel.lock` (`FILE:@@//...` / `recordedFileInputs`).
    pub lockfile_recorded_paths: HashSet<String>,
    /// Workspace-relative directories recorded in `MODULE.bazel.lock` (`DIRENTS:@@//...` / `recordedDirentsInputs`).
    pub lockfile_recorded_dirs: HashSet<String>,
    /// True iff `MODULE.bazel` is absent OR `MODULE.bazel.lock` exists and parses strictly.
    pub lockfile_proven: bool,
}

/// Discovers default Bazel 8/9 global seed files present in `workspace_path`, recursively
/// following `import`/`try-import` directives inside `.bazelrc`, `//pkg:file` references
/// inside `MODULE.bazel` (and included `*.MODULE.bazel` segments), and main-repo `FILE:`
/// recorded inputs inside `MODULE.bazel.lock`. The directory of an external repo inside the
/// workspace (`local_path_override`, `local_repository`) is a seed as a whole.
///
/// Note: `MODULE.bazel.lock` itself is handled granularly per-repo by `BzlmodDigests` / `LockChange`.
pub fn discover_global_seeds(workspace_path: &Path) -> WorkspaceSeeds {
    const CANDIDATES: &[&str] = &[
        "MODULE.bazel",
        "REPO.bazel",
        "WORKSPACE",
        "WORKSPACE.bazel",
        "WORKSPACE.bzlmod",
        ".bazelversion",
        ".bazeliskrc",
        ".bazelrc",
        ".bazelignore",
        "tools/bazel",
    ];
    let mut paths = Vec::new();
    for rel in CANDIDATES {
        let rel_path = PathBuf::from(rel);
        if workspace_path.join(&rel_path).is_file() {
            paths.push(rel_path);
        }
    }
    let canon = workspace_path.canonicalize().unwrap_or_else(|_| workspace_path.to_path_buf());
    collect_imported_bazelrc(workspace_path, &canon, Path::new(".bazelrc"), &mut paths);
    let mut module_ref_paths = HashSet::new();
    let ws = Workspace::new(workspace_path, &canon);
    let local_repos = collect_module_refs(&ws, &mut paths, &mut module_ref_paths);
    paths.extend(local_repos);

    let mut lockfile_recorded_paths = HashSet::new();
    let mut lockfile_recorded_dirs = HashSet::new();
    let has_module_bazel = workspace_path.join("MODULE.bazel").is_file();
    let lockfile_proven = if has_module_bazel {
        match std::fs::read(workspace_path.join("MODULE.bazel.lock"))
            .ok()
            .and_then(|bytes| crate::bzlmod::BzlmodDigests::try_from_lockfile_bytes(&bytes).ok())
        {
            Some(digests) => {
                for p in digests.recorded_file_paths {
                    paths.push(PathBuf::from(&p));
                    lockfile_recorded_paths.insert(p);
                }
                for d in digests.recorded_dir_paths {
                    lockfile_recorded_dirs.insert(d);
                }
                true
            }
            None => false,
        }
    } else {
        true
    };

    paths.sort();
    paths.dedup();
    // Git reports an edit of a symlinked seed under the referent's path, so each hop is a seed too.
    let mut hops = Vec::new();
    for rel in &paths {
        collect_symlink_aliases(workspace_path, &canon, &workspace_path.join(rel), &mut hops);
    }
    paths.extend(hops.into_iter().map(PathBuf::from));
    paths.sort();
    paths.dedup();
    let mut posix_paths = Vec::with_capacity(paths.len());
    for p in &paths {
        let posix = crate::label::posix_path(&p.to_string_lossy()).into_owned();
        // Any file of a local external repo can change its users, which no `//...` query lists.
        if workspace_path.join(p).is_dir() {
            posix_paths.push(format!("{posix}/**"));
        }
        posix_paths.push(posix);
    }
    WorkspaceSeeds {
        paths,
        posix_paths,
        module_ref_paths,
        lockfile_recorded_paths,
        lockfile_recorded_dirs,
        lockfile_proven,
    }
}

/// One Starlark string literal, with the call and the keyword argument that hold it.
struct Literal<'a> {
    call: &'a str,
    kwarg: &'a str,
    text: &'a str,
}

/// Reads the rest of a string after its opening quotes. `None` means that it has no end.
fn read_string<'a>(
    src: &'a str,
    chars: &mut Peekable<CharIndices>,
    quote: char,
    triple: bool,
) -> Option<&'a str> {
    let start = chars.peek()?.0;
    let mut run = 0;
    while let Some((at, c)) = chars.next_if(|&(_, c)| triple || c != '\n') {
        run = if c == quote { run + 1 } else { 0 };
        if run == if triple { 3 } else { 1 } {
            return Some(&src[start..at + 1 - run]);
        }
        if c == '\\' {
            chars.next();
        }
    }
    None
}

/// Lists the string literals of a Starlark file. Comments are skipped, so `# don't` hides nothing.
fn starlark_literals(src: &str) -> Vec<Literal<'_>> {
    let mut out = Vec::new();
    let mut calls = Vec::new();
    let (mut call, mut kwarg, mut ident) = ("", "", "");
    let mut chars = src.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        match c {
            '#' => while chars.next_if(|&(_, n)| n != '\n').is_some() {},
            '"' | '\'' => {
                let text = if chars.next_if(|&(_, n)| n == c).is_none() {
                    read_string(src, &mut chars, c, false)
                } else if chars.next_if(|&(_, n)| n == c).is_none() {
                    Some("")
                } else {
                    read_string(src, &mut chars, c, true)
                };
                if let Some(text) = text {
                    out.push(Literal { call, kwarg, text });
                }
            }
            '(' => {
                calls.push((call, std::mem::take(&mut kwarg)));
                call = std::mem::take(&mut ident);
            }
            ')' => (call, kwarg) = calls.pop().unwrap_or_default(),
            '=' => kwarg = std::mem::take(&mut ident),
            _ if c.is_alphanumeric() || c == '_' => {
                while chars.next_if(|&(_, n)| n.is_alphanumeric() || n == '_').is_some() {}
                ident = &src[at..chars.peek().map_or(src.len(), |&(end, _)| end)];
            }
            _ => {}
        }
    }
    out
}

/// The workspace as literals see it. Most literals are versions, hashes and system paths, and many
/// repeat, so this keeps the root names and asks the file system once per path.
struct Workspace<'a> {
    path: &'a Path,
    canon: &'a Path,
    root_names: HashSet<OsString>,
    kinds: RefCell<HashMap<PathBuf, Option<FileType>>>,
}

impl<'a> Workspace<'a> {
    fn new(path: &'a Path, canon: &'a Path) -> Self {
        let entries = std::fs::read_dir(path).into_iter().flatten().flatten();
        let root_names = entries.map(|e| e.file_name()).collect();
        Self { path, canon, root_names, kinds: RefCell::default() }
    }

    /// Follows symlinks. `None` means that nothing exists at `rel`.
    fn kind(&self, rel: &Path) -> Option<FileType> {
        let first = rel.components().find(|c| !matches!(c, Component::CurDir))?;
        if !self.root_names.contains(first.as_os_str()) {
            return None;
        }
        if let Some(kind) = self.kinds.borrow().get(rel) {
            return *kind;
        }
        let kind = std::fs::metadata(self.path.join(rel)).ok().map(|m| m.file_type());
        self.kinds.borrow_mut().insert(rel.to_path_buf(), kind);
        kind
    }

    fn is_file(&self, rel: &Path) -> bool {
        self.kind(rel).is_some_and(|k| k.is_file())
    }

    fn is_dir(&self, rel: &Path) -> bool {
        self.kind(rel).is_some_and(|k| k.is_dir())
    }
}

/// Resolves a label in a file of package `pkg` to the package and path of the main-repo file it
/// names. `root_names` holds the names that the root module gives itself.
fn module_label_path(
    ws: &Workspace,
    pkg: &str,
    label: &str,
    root_names: &[String],
) -> Option<(String, String)> {
    let (rest, explicit) = match label.split_once("//") {
        Some((repo, rest)) => {
            let own = matches!(repo, "" | "@" | "@@")
                || repo.strip_prefix('@').is_some_and(|r| root_names.iter().any(|n| n == r));
            (own.then_some(rest)?, rest.contains(':'))
        }
        None => (label.strip_prefix(':').unwrap_or(label), false),
    };
    let (pkg, target) = match rest.split_once(':') {
        Some((pkg, target)) => (pkg, target),
        None if label.contains("//") => (rest, rest.rsplit('/').next()?),
        None => (pkg, rest),
    };
    if target.is_empty() {
        return None;
    }
    let path = if pkg.is_empty() { target.to_owned() } else { format!("{pkg}/{target}") };
    let path = crate::label::posix_path(&path).into_owned();
    let relative = !path.contains('*')
        && Path::new(&path).components().all(|c| matches!(c, Component::Normal(_) | Component::CurDir));
    // Without `//pkg:file` a literal can be any string, so only an existing file makes it a label.
    (relative && (explicit || ws.is_file(Path::new(&path)))).then(|| (pkg.to_owned(), path))
}

/// Resolves a literal that names the directory of an external repo inside the workspace.
fn local_repo_dir(ws: &Workspace, lit: &Literal, in_module_file: bool) -> Option<PathBuf> {
    const BOUNDARY: &[&str] = &["MODULE.bazel", "REPO.bazel", "WORKSPACE", "WORKSPACE.bazel"];
    if lit.text.starts_with("//") {
        return None;
    }
    let rel = workspace_relative(ws.path, ws.canon, lit.text)?;
    let declared = lit.kwarg == "path" && (in_module_file || lit.call.ends_with("local_repository"));
    let is_repo = || declared || BOUNDARY.iter().any(|f| ws.is_file(&rel.join(f)));
    (ws.is_dir(&rel) && is_repo()).then_some(rel)
}

/// Follows the root module files and the `.bzl` files they load, because an extension can read any
/// file it has a label for. Adds each referenced file to `out` and `module_refs`, and returns the
/// directories of external repos that live inside the workspace.
fn collect_module_refs(
    ws: &Workspace,
    out: &mut Vec<PathBuf>,
    module_refs: &mut HashSet<String>,
) -> Vec<PathBuf> {
    let mut local_repos = Vec::new();
    let mut root_names = Vec::new();
    let mut pending: Vec<(String, String)> =
        ["WORKSPACE.bzlmod", "WORKSPACE", "WORKSPACE.bazel", "MODULE.bazel"]
            .map(|f| (String::new(), f.to_owned()))
            .into();
    // Separate from `module_refs`: a file can be named as data first and loaded later.
    let mut followed = HashSet::new();
    while let Some((pkg, file)) = pending.pop() {
        if !followed.insert(file.clone()) {
            continue;
        }
        let Some(text) = read_config_text(&ws.path.join(&file)) else {
            continue;
        };
        let in_bzl = file.ends_with(".bzl");
        for lit in starlark_literals(&text) {
            if lit.call == "module" && matches!(lit.kwarg, "name" | "repo_name") {
                root_names.push(lit.text.to_owned());
                continue;
            }
            local_repos.extend(local_repo_dir(ws, &lit, !in_bzl));
            let Some((pkg, path)) = module_label_path(ws, &pkg, lit.text, &root_names) else {
                continue;
            };
            if module_refs.insert(path.clone()) {
                out.push(PathBuf::from(&path));
            }
            // Inside a `.bzl`, only `load` runs another one. Other mentions are just data.
            if path.ends_with(".bzl") && (lit.call == "load" || !in_bzl) {
                pending.push((pkg, path));
            } else if path.ends_with(".MODULE.bazel") {
                pending.push((String::new(), path));
            }
        }
    }
    local_repos
}

/// Splits one bazelrc line into words the way Bazel does: quotes group, `\` escapes, `#` ends it.
fn bazelrc_words(line: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut word: Option<String> = None;
    let mut quote = None;
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => word.get_or_insert_default().extend(chars.next()),
            _ if quote == Some(c) => quote = None,
            _ if quote.is_some() => word.get_or_insert_default().push(c),
            '"' | '\'' => {
                quote = Some(c);
                word.get_or_insert_default();
            }
            '#' => break,
            _ if c.is_ascii_whitespace() => words.extend(word.take()),
            _ => word.get_or_insert_default().push(c),
        }
    }
    words.extend(word);
    words
}

/// Lexically resolves an rc import against the workspace. `None` means it lies outside.
fn workspace_relative(workspace_path: &Path, canon: &Path, raw: &str) -> Option<PathBuf> {
    let raw = match raw.strip_prefix("%workspace%") {
        Some(rest) => rest.trim_start_matches('/'),
        None => raw,
    };
    let path = Path::new(raw);
    let rel = if path.is_absolute() {
        path.strip_prefix(workspace_path).or_else(|_| path.strip_prefix(canon)).ok()?
    } else {
        path
    };
    let mut out = PathBuf::new();
    for c in rel.components() {
        match c {
            Component::Normal(s) => out.push(s),
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    return None;
                }
            }
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    (!out.as_os_str().is_empty()).then_some(out)
}

fn collect_imported_bazelrc(
    workspace_path: &Path,
    canon: &Path,
    rel_rc: &Path,
    out: &mut Vec<PathBuf>,
) {
    let mut visited = HashSet::from([rel_rc.to_path_buf()]);
    let mut pending = vec![rel_rc.to_path_buf()];
    while let Some(rc) = pending.pop() {
        let Some(text) = read_config_text(&workspace_path.join(rc)) else {
            continue;
        };
        // Bazel joins continued lines before it looks for comments.
        for line in text.replace("\\\r\n", "").replace("\\\n", "").lines() {
            let words = bazelrc_words(line);
            let [directive, .., target] = words.as_slice() else {
                continue;
            };
            // Covers `import`, `try-import` and `try-import-if-bazel-version <range>`.
            if !directive.strip_prefix("try-").unwrap_or(directive).starts_with("import") {
                continue;
            }
            // An absent `try-import` file is still a seed, so adding it is a global change (N23).
            if let Some(next) = workspace_relative(workspace_path, canon, target)
                && visited.insert(next.clone())
            {
                out.push(next.clone());
                pending.push(next);
            }
        }
    }
}

/// Reads a Bazel config file as Bazel does: bytes that are not UTF-8 are legal, for example in a
/// comment, and must not hide the rest of the file.
fn read_config_text(path: &Path) -> Option<String> {
    let bytes = std::fs::read(path).ok()?;
    Some(String::from_utf8_lossy(&bytes).into_owned())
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
            let bytes = p.as_os_str().as_encoded_bytes();
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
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

    /// A stray seed forces a full rebuild, and a `*` in a seed would act as a glob.
    #[test]
    fn module_refs_hold_only_labels_of_main_repo_files() {
        let tmp = tempfile::tempdir().unwrap();
        let ws = tmp.path();
        std::fs::create_dir_all(ws.join("sub/dir")).unwrap();
        for f in ["note.txt", "real.txt", "sub/in.txt"] {
            std::fs::write(ws.join(f), "").unwrap();
        }
        let labels = "['1.0.0', 'real.txt', 'sub/in.txt', 'sub/absent.txt', 'sub', '//:*', \
                      '//:../up.txt', '//sub:gone.txt', '//sub:dir']";
        let module = format!("# x = 'note.txt'\nf(a = {labels})\n");
        std::fs::write(ws.join("MODULE.bazel"), module).unwrap();
        let seeds = discover_global_seeds(ws);
        let mut refs: Vec<_> = seeds.module_ref_paths.iter().map(String::as_str).collect();
        refs.sort_unstable();
        assert_eq!(refs, ["real.txt", "sub/dir", "sub/gone.txt", "sub/in.txt"]);
        assert!(seeds.posix_paths.contains(&"sub/dir/**".to_string()));
        assert!(!seeds.posix_paths.contains(&"real.txt/**".to_string()));
    }

    #[test]
    fn only_a_directory_is_a_local_repo() {
        let tmp = tempfile::tempdir().unwrap();
        let ws = tmp.path();
        std::fs::create_dir_all(ws.join("repo/sub")).unwrap();
        std::fs::write(ws.join("repo/note.txt"), "").unwrap();
        let module = "f(path = 'repo/sub')\nf(path = 'repo/note.txt')\nf(path = 'repo/absent')\n";
        std::fs::write(ws.join("MODULE.bazel"), module).unwrap();
        let seeds = discover_global_seeds(ws);
        assert!(seeds.posix_paths.contains(&"repo/sub/**".to_string()));
        assert!(!seeds.posix_paths.contains(&"repo/absent".to_string()));
    }

    #[test]
    fn a_triple_quoted_string_is_one_literal() {
        let src = "f(a = \"\"\"x \"README.md\"\n'y' \\\"\"\" z\"\"\", b = '', c = \"d\")";
        let lits = starlark_literals(src);
        let texts: Vec<&str> = lits.iter().map(|l| l.text).collect();
        assert_eq!(texts, ["x \"README.md\"\n'y' \\\"\"\" z", "", "d"]);
        assert_eq!((lits[2].call, lits[2].kwarg), ("f", "c"));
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
