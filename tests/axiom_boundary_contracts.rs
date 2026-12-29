//! Executable boundary axiom contract suite locked 1-to-1 to `spec/AXIOMS.md`.
//!
//! Every external boundary assumption made by `spec/MerkleDag.lean`, `spec/MerkleDag.tla`,
//! and `spec/InvertedActionCache.tla` has a dedicated `fn ax_*` contract test below.
//! All tests are self-contained (real Git, real FS, scripted fake-Bazel, pure APIs) so the
//! entire suite runs cleanly under both `cargo test` and Bazel's `darwin-sandbox`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, Cursor};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, UNIX_EPOCH};

use prost::Message;
use rustc_hash::FxHashSet;
use tempfile::TempDir;

use bazel_delta::aquery::{
    ActionGraphContainer, AqueryAction, AqueryArtifact, AqueryTarget, DepSetOfFiles, FileChange,
    FileChangeKind, InvertedActionIndex, PathFragment, StreamedAqueryReader, query_action_index,
};
use bazel_delta::bazel::{BazelQueryOptions, discover_default_seeds, query_build_graph};
use bazel_delta::cache::FileHashCache;
use bazel_delta::git::{changed_files, read_file_at_ref};
use bazel_delta::graph::BuildGraph;
use bazel_delta::hasher::{HashConfig, compute_graph_hashes, compute_seed_digest, hash_file};
use bazel_delta::mq_impact::{
    BarrierClass, ImpactChange, ImpactMode, ImpactRequest, MqImpactConfig,
    extract_module_bazel_paths, run_mq_impact,
};
use bazel_delta::policy::discover_global_seeds;
use bazel_delta::proto::{
    Attribute, Rule, Selector, SelectorEntry, SelectorList, SourceFile, StreamedCqueryReader,
    StreamedProtoReader, Target, encode_streamed_target, target_type,
};
use bazel_delta::baseline::{ReverseIndex, write_tgr1_atomic};
use bazel_delta::git::git_name_status;
use bazel_delta::skr1::Skr1Index;
use bazel_delta::snapshot::{Snapshot, SnapshotFormat, SnapshotProvenance};
use bazel_delta::tcb::{
    CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, Skr1RawOutcome,
    is_root_global, parse_git_status_strict,
};
use bazel_delta::tgr1::{Tgr1EvalRequest, Tgr1Index, Tgr1ReuseDecision, Tgr1ReuseRequest};

// ---------------------------------------------------------------------------
// Shared test helpers (Git, Fake Bazel, Proto encoding, CLI binary lookup)
// ---------------------------------------------------------------------------

fn bazel_delta_bin() -> PathBuf {
    let raw = option_env!("CARGO_BIN_EXE_bazel-delta")
        .map(PathBuf::from)
        .or_else(|| std::env::var("CARGO_BIN_EXE_bazel-delta").ok().map(PathBuf::from))
        .expect("CARGO_BIN_EXE_bazel-delta must be set by Cargo or BUILD.bazel");
    if raw.is_absolute() {
        raw
    } else {
        std::env::current_dir().unwrap().join(raw)
    }
}

fn write_rel(root: &Path, rel: &str, content: &[u8]) {
    let p = root.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, content).unwrap();
}

fn git_run(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "Axiom Test")
        .env("GIT_AUTHOR_EMAIL", "axiom@example.com")
        .env("GIT_COMMITTER_NAME", "Axiom Test")
        .env("GIT_COMMITTER_EMAIL", "axiom@example.com")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("failed to run git {args:?}: {e}"));
    assert!(
        out.status.success(),
        "git {args:?} failed ({}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn init_git_repo(dir: &Path) {
    git_run(dir, &["init", "-b", "main"]);
    git_run(dir, &["config", "user.name", "Axiom Test"]);
    git_run(dir, &["config", "user.email", "axiom@example.com"]);
    git_run(dir, &["config", "commit.gpgsign", "false"]);
}

fn encode_aquery_container(c: &ActionGraphContainer) -> Vec<u8> {
    let mut out = Vec::new();
    c.encode_length_delimited(&mut out)
        .expect("encode ActionGraphContainer");
    out
}

/// Creates an executable fake-Bazel script that logs each invocation's argv (one arg per line,
/// separated by `---`) to `log_path`, writes `stdout_payload` to stdout, and exits with `exit_code`.
#[cfg(unix)]
fn write_fake_bazel(
    dir: &Path,
    name: &str,
    stdout_payload: &[u8],
    exit_code: i32,
) -> (PathBuf, PathBuf) {
    use std::os::unix::fs::PermissionsExt;

    let payload_path = dir.join(format!("{name}.payload.bin"));
    let log_path = dir.join(format!("{name}.argv.log"));
    let script_path = dir.join(name);
    fs::write(&payload_path, stdout_payload).unwrap();
    let script = format!(
        "#!/bin/sh\nfor a in \"$@\"; do printf '%s\\n' \"$a\" >> '{}'; done\nprintf '%s\\n' '---' >> '{}'\ncat '{}'\nexit {}\n",
        log_path.display(),
        log_path.display(),
        payload_path.display(),
        exit_code,
    );
    fs::write(&script_path, script).unwrap();
    fs::set_permissions(&script_path, fs::Permissions::from_mode(0o755)).unwrap();
    (script_path, log_path)
}

#[cfg(unix)]
fn write_fail_if_called_bazel(dir: &Path, name: &str) -> (PathBuf, PathBuf) {
    use std::os::unix::fs::PermissionsExt;

    let marker = dir.join(format!("{name}.called"));
    let script_path = dir.join(name);
    let script = format!(
        "#!/bin/sh\necho called > '{}'\necho 'fake bazel must not be called' >&2\nexit 99\n",
        marker.display(),
    );
    fs::write(&script_path, script).unwrap();
    fs::set_permissions(&script_path, fs::Permissions::from_mode(0o755)).unwrap();
    (script_path, marker)
}

fn make_simple_aquery_container(target_label: &str, src_path: &str, out_path: &str) -> ActionGraphContainer {
    ActionGraphContainer {
        path_fragments: vec![
            PathFragment { id: 1, label: src_path.into(), parent_id: 0 },
            PathFragment { id: 2, label: out_path.into(), parent_id: 0 },
        ],
        artifacts: vec![
            AqueryArtifact { id: 10, path_fragment_id: 1, is_tree_artifact: false },
            AqueryArtifact { id: 11, path_fragment_id: 2, is_tree_artifact: false },
        ],
        dep_set_of_files: vec![DepSetOfFiles {
            id: 20,
            transitive_dep_set_ids: vec![],
            direct_artifact_ids: vec![10],
        }],
        targets: vec![AqueryTarget {
            id: 30,
            label: target_label.into(),
            rule_class_id: 1,
        }],
        actions: vec![AqueryAction {
            target_id: 30,
            mnemonic: "Genrule".into(),
            action_key: "k1".into(),
            input_dep_set_ids: vec![20],
            output_ids: vec![11],
            primary_output_id: 11,
            ..Default::default()
        }],
        ..Default::default()
    }
}

// ===========================================================================
// 1. Git Boundary Axiom Contracts (AX-GIT-01 .. AX-GIT-07)
// ===========================================================================

#[test]
fn ax_git_01_nested_workspace_read_file_at_ref() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, "MODULE.bazel.lock", b"ROOT_LOCKFILE\n");
    write_rel(repo, "nested/ws/MODULE.bazel.lock", b"NESTED_LOCKFILE_V1\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "initial"]);
    let sha1 = git_run(repo, &["rev-parse", "HEAD"]);

    write_rel(repo, "nested/ws/MODULE.bazel.lock", b"NESTED_LOCKFILE_V2\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "update nested"]);

    let nested_ws = repo.join("nested/ws");
    let at_sha1 = read_file_at_ref(&nested_ws, &sha1, "MODULE.bazel.lock")
        .expect("valid ref + nested path must succeed");
    assert_eq!(at_sha1.as_deref(), Some(b"NESTED_LOCKFILE_V1\n".as_slice()));

    let at_head = read_file_at_ref(&nested_ws, "HEAD", "MODULE.bazel.lock")
        .expect("valid HEAD + nested path must succeed");
    assert_eq!(at_head.as_deref(), Some(b"NESTED_LOCKFILE_V2\n".as_slice()));

    let absent = read_file_at_ref(&nested_ws, "HEAD", "does_not_exist.txt")
        .expect("valid ref + absent file must return Ok(None)");
    assert_eq!(absent, None);
}

#[test]
fn ax_git_02_symlink_120000_upgrades_to_type_changed() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, "a.txt", b"alpha\n");
    write_rel(repo, "b.txt", b"beta\n");

    // Stage a real 120000 gitlink/symlink blob portably via git index + symlink on unix.
    #[cfg(unix)]
    std::os::unix::fs::symlink("a.txt", repo.join("link.txt")).unwrap();
    #[cfg(not(unix))]
    {
        let oid = git_run(repo, &["hash-object", "-w", "--stdin"]);
        let _ = oid;
    }

    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "c1"]);
    let c1 = git_run(repo, &["rev-parse", "HEAD"]);

    #[cfg(unix)]
    {
        fs::remove_file(repo.join("link.txt")).unwrap();
        std::os::unix::fs::symlink("b.txt", repo.join("link.txt")).unwrap();
    }
    git_run(repo, &["add", "link.txt"]);
    git_run(repo, &["commit", "-m", "retarget symlink"]);
    let c2 = git_run(repo, &["rev-parse", "HEAD"]);

    let changes = git_name_status(repo, &c1, &c2).expect("git_name_status on symlink retarget");
    assert_eq!(
        changes,
        vec![FileChange {
            kind: FileChangeKind::TypeChanged,
            path: "link.txt".into(),
        }],
        "120000 -> 120000 symlink retarget must upgrade Git `M` to FileChangeKind::TypeChanged"
    );
}

#[test]
fn ax_git_03_no_renames_splits_into_delete_and_add() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    // Distinct multi-line payload so Git's default rename detector would definitely emit R100.
    let payload: String = (0..100).map(|i| format!("unique line number {i:04}\n")).collect();
    write_rel(repo, "pkg/old_name.rs", payload.as_bytes());
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "add old_name"]);
    let c1 = git_run(repo, &["rev-parse", "HEAD"]);

    git_run(repo, &["mv", "pkg/old_name.rs", "pkg/new_name.rs"]);
    git_run(repo, &["commit", "-m", "rename file"]);
    let c2 = git_run(repo, &["rev-parse", "HEAD"]);

    let changes = git_name_status(repo, &c1, &c2).expect("git_name_status with --no-renames");
    assert!(
        changes.contains(&FileChange {
            kind: FileChangeKind::Deleted,
            path: "pkg/old_name.rs".into(),
        }),
        "rename must emit Deleted for old path, got {changes:?}"
    );
    assert!(
        changes.contains(&FileChange {
            kind: FileChangeKind::Added,
            path: "pkg/new_name.rs".into(),
        }),
        "rename must emit Added for new path, got {changes:?}"
    );
    assert!(
        changes.iter().all(|c| c.kind != FileChangeKind::Renamed),
        "--no-renames must never emit FileChangeKind::Renamed"
    );

    // Strict TCB parser must also fail closed on unexpanded R/C/unknown bytes.
    assert!(parse_git_status_strict(Some(b'R')).is_err());
    assert!(parse_git_status_strict(Some(b'C')).is_err());
    assert!(parse_git_status_strict(Some(b'X')).is_err());
    assert!(parse_git_status_strict(None).is_err());
}

#[test]
fn ax_git_04_untracked_working_tree_files_emitted_as_added() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, ".gitignore", b"*.ignored\n");
    write_rel(repo, "pkg/tracked.rs", b"fn a() {}\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "initial"]);

    write_rel(repo, "pkg/untracked_new.rs", b"fn b() {}\n");
    write_rel(repo, "pkg/skip_me.ignored", b"noise\n");

    let changes = git_name_status(repo, "HEAD", "").expect("working-tree git_name_status");
    assert!(
        changes.contains(&FileChange {
            kind: FileChangeKind::Added,
            path: "pkg/untracked_new.rs".into(),
        }),
        "untracked non-ignored working-tree file must be emitted as Added, got {changes:?}"
    );
    assert!(
        !changes.iter().any(|c| c.path.ends_with(".ignored")),
        "gitignored files must not be reported as untracked Added files"
    );
}

#[test]
fn ax_git_05_whitespace_and_unicode_z_lossless_paths() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, "README.md", b"init\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "init"]);
    let c1 = git_run(repo, &["rev-parse", "HEAD"]);

    let tricky_paths = [
        "pkg/ leading and trailing .txt",
        "pkg/café_日本語_αβγ.rs",
        "pkg/with \"quotes\" and\ttab.txt",
    ];
    for p in &tricky_paths {
        write_rel(repo, p, b"payload\n");
    }
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "tricky paths"]);
    let c2 = git_run(repo, &["rev-parse", "HEAD"]);

    let raw_changes = git_name_status(repo, &c1, &c2).expect("git_name_status -z");
    let name_only = changed_files(repo, &c1, Some(&c2)).expect("changed_files -z");

    let raw_set: BTreeSet<String> = raw_changes.into_iter().map(|c| c.path).collect();
    let name_set: BTreeSet<String> = name_only.into_iter().collect();
    for expected in &tricky_paths {
        assert!(
            raw_set.contains(*expected),
            "git_name_status lost path {expected:?}; got {raw_set:?}"
        );
        assert!(
            name_set.contains(*expected),
            "changed_files lost path {expected:?}; got {name_set:?}"
        );
        let parsed = CanonicalPath::parse(expected).expect("CanonicalPath must preserve path");
        assert_eq!(parsed.as_str(), *expected);
    }
}

#[test]
fn ax_git_06_invalid_ref_fails_closed() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, "a.txt", b"hello\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "init"]);

    let bad_ref = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef";
    assert!(
        read_file_at_ref(repo, bad_ref, "a.txt").is_err(),
        "read_file_at_ref MUST fail closed on invalid 40-hex ref even when path exists on disk"
    );
    assert!(
        read_file_at_ref(repo, bad_ref, "missing.txt").is_err(),
        "read_file_at_ref MUST fail closed on invalid 40-hex ref when path is absent on disk"
    );
    assert!(
        bazel_delta::git::diff_bzlmod_lockfile_strict(repo, bad_ref, Some("HEAD")).is_err(),
        "diff_bzlmod_lockfile_strict MUST fail closed on invalid base ref"
    );
    assert!(
        changed_files(repo, bad_ref, Some("HEAD")).is_err(),
        "changed_files MUST fail closed on invalid ref"
    );
    assert!(
        git_name_status(repo, bad_ref, "HEAD").is_err(),
        "git_name_status MUST fail closed on invalid ref"
    );
}

#[test]
fn ax_git_07_checkout_head_and_req_base_sha_mismatch_fails_closed() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, "pkg/a.rs", b"v1\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "c1"]);
    let c1 = git_run(repo, &["rev-parse", "HEAD"]);

    write_rel(repo, "pkg/a.rs", b"v2\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "c2"]);
    let c2 = git_run(repo, &["rev-parse", "HEAD"]);

    // Detach checkout back to c1 while requesting analysis of c2.
    git_run(repo, &["checkout", "--detach", &c1]);

    #[cfg(unix)]
    {
        let tool_dir = TempDir::new().unwrap();
        let (fake_bazel, called_marker) = write_fail_if_called_bazel(tool_dir.path(), "no_bazel");

        // (a) mq-impact: checked-out HEAD (c1) != req.base_sha (c2) -> Barrier(ErrorOrTimeout).
        for bad_base in [c2.as_str(), "", "nonexistent_sha"] {
            let req = ImpactRequest {
                schema_version: 1,
                base_sha: bad_base.to_string(),
                changes: vec![ImpactChange {
                    id: "item-1".into(),
                    paths: vec!["pkg/a.rs".into()],
                    file_changes: vec![],
                }],
            };
            let resp = run_mq_impact(
                fake_bazel.to_str().unwrap(),
                repo,
                &MqImpactConfig::default(),
                &req,
            )
            .expect("mq-impact should fail closed as Barrier without crashing");
            let imp = resp.results.get("item-1").unwrap();
            assert_eq!(imp.mode, ImpactMode::Barrier, "base_sha={bad_base:?}");
            assert_eq!(imp.barrier_class, BarrierClass::ErrorOrTimeout);
            assert!(
                !called_marker.exists(),
                "Bazel must not be invoked when HEAD != req.base_sha"
            );
        }

        // (b) CLI `diff`: checkout is at c1, explicit `--head c2` differs -> fail closed to `//...`.
        let out = Command::new(bazel_delta_bin())
            .args([
                "diff",
                "--workspacePath",
                repo.to_str().unwrap(),
                "--base",
                &c1,
                "--head",
                &c2,
                "--bazelPath",
                fake_bazel.to_str().unwrap(),
                "--json",
            ])
            .output()
            .expect("run bazel-delta diff");
        assert!(
            out.status.success(),
            "bazel-delta diff failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["full_rebuild"], serde_json::Value::Bool(true));
        let targets = parsed["impacted_targets"].as_array().unwrap();
        assert!(
            targets.iter().any(|v| v.as_str() == Some("//...")),
            "checkout vs --head mismatch must emit //..., got {parsed}"
        );
        let triggers = parsed["full_rebuild_triggers"].as_array().unwrap();
        assert!(
            triggers
                .iter()
                .any(|t| t["pattern"].as_str() == Some("checkout_head_mismatch")),
            "expected checkout_head_mismatch trigger, got {parsed}"
        );
    }
}

#[test]
fn ax_git_08_object_existence_and_canonical_stored_oid_rejection() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, "pkg/a.rs", b"v1\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "c1"]);
    let c1 = git_run(repo, &["rev-parse", "HEAD"]);
    let t1 = git_run(repo, &["rev-parse", "HEAD^{tree}"]);
    let short_c1 = &c1[..12];

    // Astra #3: `git rev-parse --verify <nonexistent-40-hex>` succeeds in Git without proving
    // object existence; `git_rev_parse` & `resolve_git_object` MUST reject nonexistent 40-hex OIDs.
    let nonexistent = "1111111111111111111111111111111111111111";
    assert_eq!(
        bazel_delta::git::git_rev_parse(repo, nonexistent),
        None,
        "git_rev_parse must reject nonexistent 40-hex OID"
    );
    assert_eq!(bazel_delta::git::resolve_git_object(repo, nonexistent), None);
    assert_eq!(
        bazel_delta::git::resolve_stored_git_object(repo, nonexistent),
        None
    );

    // Astra #4: stored identities MUST be canonical full hex OIDs; reject symbolic/short/flag refs.
    for bad in ["", "HEAD", "main", "HEAD~1", short_c1, "--all", "-n"] {
        assert_eq!(
            bazel_delta::git::resolve_stored_git_object(repo, bad),
            None,
            "resolve_stored_git_object must reject non-canonical stored id `{bad}`"
        );
        assert!(
            matches!(
                bazel_delta::policy::resolve_baseline_match(repo, bad, &c1),
                bazel_delta::policy::BaselineMatch::Unavailable(_)
            ),
            "resolve_baseline_match must fail closed on non-canonical stored id `{bad}`"
        );
    }

    // Valid commit & tree OIDs resolve with exact typed kinds.
    let obj_c = bazel_delta::git::resolve_stored_git_object(repo, &c1).unwrap();
    assert_eq!(obj_c.kind, bazel_delta::git::GitObjectKind::Commit);
    assert_eq!(obj_c.tree_oid, t1);
    let obj_t = bazel_delta::git::resolve_stored_git_object(repo, &t1).unwrap();
    assert_eq!(obj_t.kind, bazel_delta::git::GitObjectKind::Tree);
    assert_eq!(obj_t.oid, t1);

    // Astra #7 & P1-11/P1-12: Empty or option-shaped refs MUST be rejected everywhere.
    assert!(
        git_name_status(repo, "", "HEAD").is_err(),
        "git_name_status must fail closed on empty base ref"
    );
    assert!(
        bazel_delta::git::git_name_status_with_gitlinks(repo, &c1, Some("")).is_err(),
        "explicit empty head must fail closed"
    );
    assert!(
        bazel_delta::git::git_name_status_with_gitlinks(repo, &c1, Some("--diff-filter=A")).is_err(),
        "option-shaped head must fail closed"
    );
    assert!(
        bazel_delta::git::changed_files(repo, "", Some("HEAD")).is_err(),
        "changed_files must fail closed on empty base ref"
    );
    assert!(
        bazel_delta::git::read_file_at_ref(repo, "", "pkg/a.rs").is_err(),
        "read_file_at_ref must reject empty ref (never read index `:./path`)"
    );

    // P1-10: Replacement objects (`refs/replace/*`) must be ignored (`--no-replace-objects`).
    write_rel(repo, "pkg/a.rs", b"v2\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "c2"]);
    let c2 = git_run(repo, &["rev-parse", "HEAD"]);
    let t2 = git_run(repo, &["rev-parse", "HEAD^{tree}"]);
    assert_ne!(t1, t2);
    git_run(repo, &["replace", &c1, &c2]);
    assert_eq!(
        bazel_delta::git::git_tree_sha(repo, &c1).as_deref(),
        Some(t1.as_str()),
        "--no-replace-objects must resolve original c1 tree t1, not replacement t2"
    );

    // P1-09: SHA-256 repository accepts full 64-hex stored OID and REJECTS 40-hex abbreviation!
    let sha256_tmp = TempDir::new().unwrap();
    let sha256_repo = sha256_tmp.path();
    if Command::new("git")
        .args(["init", "--object-format=sha256"])
        .current_dir(sha256_repo)
        .output()
        .is_ok_and(|o| o.status.success())
    {
        git_run(sha256_repo, &["config", "user.email", "test@example.com"]);
        git_run(sha256_repo, &["config", "user.name", "Test"]);
        write_rel(sha256_repo, "x.txt", b"sha256\n");
        git_run(sha256_repo, &["add", "."]);
        git_run(sha256_repo, &["commit", "-m", "init"]);
        let full64 = git_run(sha256_repo, &["rev-parse", "HEAD"]);
        assert_eq!(full64.len(), 64);
        assert!(bazel_delta::git::resolve_stored_git_object(sha256_repo, &full64).is_some());
        assert_eq!(
            bazel_delta::git::resolve_stored_git_object(sha256_repo, &full64[..40]),
            None,
            "40-char abbreviation in a 64-char SHA-256 repo must be rejected"
        );
    }
}

#[test]
fn ax_git_09_opt_in_tree_sha_equivalence_and_ephemeral_commit_eviction() {
    use bazel_delta::policy::{
        BaselineMatch, SnapshotAdmission, admit_base_snapshot, observe_git_revision_state,
        resolve_baseline_match,
    };
    use bazel_delta::snapshot::{Snapshot, SnapshotProvenance};

    let origin_tmp = TempDir::new().unwrap();
    let origin = origin_tmp.path();
    init_git_repo(origin);

    write_rel(origin, "pkg/a.rs", b"v1\n");
    git_run(origin, &["add", "."]);
    git_run(origin, &["commit", "-m", "c0"]);
    let c0 = git_run(origin, &["rev-parse", "HEAD"]);
    let t0 = git_run(origin, &["rev-parse", "HEAD^{tree}"]);

    // Ephemeral PR/merge-queue commit `c_ephem` producing tree `t1`.
    git_run(origin, &["checkout", "-b", "ephem"]);
    write_rel(origin, "pkg/a.rs", b"v2\n");
    git_run(origin, &["add", "."]);
    git_run(origin, &["commit", "-m", "ephemeral merge-queue commit"]);
    let c_ephem = git_run(origin, &["rev-parse", "HEAD"]);
    let t1 = git_run(origin, &["rev-parse", "HEAD^{tree}"]);

    // Main receives a squash-merge commit `c_squash` with a DIFFERENT commit SHA but IDENTICAL tree `t1`!
    git_run(origin, &["checkout", &c0]);
    git_run(origin, &["checkout", "-B", "main"]);
    write_rel(origin, "pkg/a.rs", b"v2\n");
    git_run(origin, &["add", "."]);
    git_run(origin, &["commit", "-m", "squash commit on main"]);
    let c_squash = git_run(origin, &["rev-parse", "HEAD"]);
    assert_ne!(c_ephem, c_squash);
    assert_eq!(git_run(origin, &["rev-parse", "HEAD^{tree}"]), t1);

    // 1. In `origin` (both `c_ephem` and `c_squash` exist):
    //    - Opt-in tree-addressed baseline `t1` matches `c_squash` as Exact!
    assert_eq!(
        resolve_baseline_match(origin, &t1, &c_squash),
        BaselineMatch::Exact {
            eval_base_sha: t1.clone()
        }
    );
    //    - Commit-addressed baseline `c_ephem` does NOT silently auto-peel (Astra #11): Stale, not Exact!
    assert_eq!(
        resolve_baseline_match(origin, &c_ephem, &c_squash),
        BaselineMatch::Stale {
            stored_oid: c_ephem.clone(),
            target_oid: c_squash.clone(),
        }
    );
    //    - AX-GIT-07 stays independent: checked out at `c_squash`, commit-valued `c_ephem` is mismatched!
    let rev_mismatch = observe_git_revision_state(origin, Some(&c_ephem), None);
    assert!(
        !rev_mismatch.base_matches_checkout,
        "distinct same-tree commits must NOT satisfy commit-valued AX-GIT-07 checkout alignment"
    );
    //    - Explicit tree-valued request `t1` aligns with checkout `c_squash` (whose tree is `t1`).
    let rev_tree = observe_git_revision_state(origin, Some(&t1), None);
    assert!(rev_tree.base_matches_checkout);

    // 2. Shallow depth-1 clone of `main`: `c_ephem` is ABSENT from the clone ODB, while tree `t1` IS present!
    let clone_tmp = TempDir::new().unwrap();
    let clone_dir = clone_tmp.path().join("clone");
    let clone_url = format!("file://{}", origin.display());
    let clone_status = Command::new("git")
        .args([
            "clone",
            "--depth=1",
            "--branch",
            "main",
            &clone_url,
            clone_dir.to_str().unwrap(),
        ])
        .output()
        .expect("git clone --depth=1");
    assert!(
        clone_status.status.success(),
        "clone failed: {}",
        String::from_utf8_lossy(&clone_status.stderr)
    );

    // Tree-addressed baseline `t1` hits Exact even though `c_ephem` was never fetched!
    assert_eq!(
        resolve_baseline_match(&clone_dir, &t1, &c_squash),
        BaselineMatch::Exact {
            eval_base_sha: t1.clone()
        }
    );
    // Commit-addressed baseline `c_ephem` fails closed (Unavailable) when absent from clone!
    assert!(matches!(
        resolve_baseline_match(&clone_dir, &c_ephem, &c_squash),
        BaselineMatch::Unavailable(_)
    ));
    // Stale tree `t0` absent from depth-1 clone also fails closed (Unavailable)!
    assert!(matches!(
        resolve_baseline_match(&clone_dir, &t0, &c_squash),
        BaselineMatch::Unavailable(_)
    ));

    // 3. Snapshot admission: tree-addressed BDLT v4 snapshot matches `c_squash` as TrustedExact;
    //    wrong-tree/missing-commit snapshots are Rejected!
    let make_snap = |sha: &str| Snapshot {
        entries: vec![],
        has_metadata: true,
        provenance: Some(SnapshotProvenance {
            base_sha: sha.to_string(),
            query_expr: "//...:*".into(),
            flags_hash: "query:default".into(),
            workspace_clean: true,
            partial_keep_going: false,
        }),
    };
    assert_eq!(
        admit_base_snapshot(&clone_dir, &make_snap(&t1), &c_squash, "//...:*", "query:default"),
        SnapshotAdmission::TrustedExact
    );
    assert!(matches!(
        admit_base_snapshot(&clone_dir, &make_snap(&c_ephem), &c_squash, "//...:*", "query:default"),
        SnapshotAdmission::Rejected(_)
    ));
    assert!(matches!(
        admit_base_snapshot(&origin, &make_snap(&t0), &c_squash, "//...:*", "query:default"),
        SnapshotAdmission::Rejected(_)
    ));

    // P0-01: Non-Git directory must NEVER bypass `admit_base_snapshot` into `TrustedExact`!
    let non_git = TempDir::new().unwrap();
    assert!(matches!(
        admit_base_snapshot(non_git.path(), &make_snap("main"), "main", "//...:*", "query:default"),
        SnapshotAdmission::Rejected(_)
    ));
}

#[test]
fn ax_git_10_gitlink_type_changed_and_sparse_checkout_not_clean() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    // Submodule repo whose commit advances between c1 and c2.
    let sub_tmp = TempDir::new().unwrap();
    let sub = sub_tmp.path();
    init_git_repo(sub);
    write_rel(sub, "lib.h", b"v1\n");
    git_run(sub, &["add", "."]);
    git_run(sub, &["commit", "-m", "sub1"]);
    let sub_c1 = git_run(sub, &["rev-parse", "HEAD"]);
    write_rel(sub, "lib.h", b"v2\n");
    git_run(sub, &["add", "."]);
    git_run(sub, &["commit", "-m", "sub2"]);
    let sub_c2 = git_run(sub, &["rev-parse", "HEAD"]);

    write_rel(repo, "app/main.cc", b"int main() {}\n");
    git_run(repo, &["add", "."]);
    git_run(
        repo,
        &[
            "update-index",
            "--add",
            "--cacheinfo",
            &format!("160000,{sub_c1},vendor/lib"),
        ],
    );
    git_run(repo, &["commit", "-m", "c1"]);
    let c1 = git_run(repo, &["rev-parse", "HEAD"]);

    git_run(
        repo,
        &[
            "update-index",
            "--cacheinfo",
            &format!("160000,{sub_c2},vendor/lib"),
        ],
    );
    git_run(repo, &["commit", "-m", "c2"]);
    let c2 = git_run(repo, &["rev-parse", "HEAD"]);

    // Even when user config sets diff.ignoreSubmodules=all, gitlink bump MUST surface as TypeChanged!
    git_run(repo, &["config", "diff.ignoreSubmodules", "all"]);
    let changes = git_name_status(repo, &c1, &c2).unwrap();
    assert_eq!(changes.len(), 1, "expected gitlink change, got {changes:?}");
    assert_eq!(changes[0].path, "vendor/lib");
    assert_eq!(
        changes[0].kind,
        FileChangeKind::TypeChanged,
        "gitlink 160000->160000 must upgrade to TypeChanged so stale drift fails closed"
    );

    // Astra #15: `status.showUntrackedFiles=no` must NOT hide untracked files from `git_workspace_is_clean`.
    let clean_repo = TempDir::new().unwrap();
    init_git_repo(clean_repo.path());
    write_rel(clean_repo.path(), "a.txt", b"ok\n");
    git_run(clean_repo.path(), &["add", "."]);
    git_run(clean_repo.path(), &["commit", "-m", "init"]);
    assert!(bazel_delta::git::git_workspace_is_clean(clean_repo.path()));

    git_run(clean_repo.path(), &["config", "status.showUntrackedFiles", "no"]);
    write_rel(clean_repo.path(), "sneaky_untracked.txt", b"dirty\n");
    assert!(
        !bazel_delta::git::git_workspace_is_clean(clean_repo.path()),
        "untracked file must mark workspace dirty even with status.showUntrackedFiles=no"
    );
    fs::remove_file(clean_repo.path().join("sneaky_untracked.txt")).unwrap();
    assert!(bazel_delta::git::git_workspace_is_clean(clean_repo.path()));

    // Astra #9: sparse checkout MUST NOT be reported clean for trusted workspace-complete attribution.
    git_run(clean_repo.path(), &["config", "core.sparseCheckout", "true"]);
    assert!(
        !bazel_delta::git::git_workspace_is_clean(clean_repo.path()),
        "sparse checkout must not be treated as clean full workspace"
    );
    git_run(clean_repo.path(), &["config", "--unset", "core.sparseCheckout"]);
    assert!(bazel_delta::git::git_workspace_is_clean(clean_repo.path()));

    // Skip-worktree bit (`S` in `git ls-files -v -z`) must also reject clean attribution.
    git_run(clean_repo.path(), &["update-index", "--skip-worktree", "a.txt"]);
    assert!(
        !bazel_delta::git::git_workspace_is_clean(clean_repo.path()),
        "skip-worktree entry must not be treated as clean full workspace"
    );
    git_run(clean_repo.path(), &["update-index", "--no-skip-worktree", "a.txt"]);
    assert!(bazel_delta::git::git_workspace_is_clean(clean_repo.path()));

    // P0-03: Assume-unchanged (`h` lowercase) and combined skip-worktree+assume-unchanged (`s`)
    // MUST also reject clean attribution!
    git_run(clean_repo.path(), &["update-index", "--assume-unchanged", "a.txt"]);
    assert!(
        !bazel_delta::git::git_workspace_is_clean(clean_repo.path()),
        "assume-unchanged (`h`) entry must not be treated as clean"
    );
    git_run(clean_repo.path(), &["update-index", "--skip-worktree", "a.txt"]);
    assert!(
        !bazel_delta::git::git_workspace_is_clean(clean_repo.path()),
        "combined assume-unchanged + skip-worktree (`s`) must not be treated as clean"
    );
}

#[test]
fn ax_git_11_nested_workspace_scope_isolates_tree_keys_and_fingerprints() {
    use bazel_delta::policy::{
        SnapshotAdmission, admit_base_snapshot, index_flags_fingerprint_for_workspace,
        snapshot_flags_fingerprint_for_workspace,
    };
    use bazel_delta::snapshot::{Snapshot, SnapshotProvenance};

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);

    write_rel(repo, "mobile/MODULE.bazel", b"module(name = \"mobile\")\n");
    write_rel(repo, "backend/MODULE.bazel", b"module(name = \"backend\")\n");
    git_run(repo, &["add", "."]);
    git_run(repo, &["commit", "-m", "dual nested workspaces"]);
    let head_sha = git_run(repo, &["rev-parse", "HEAD"]);
    let tree_sha = git_run(repo, &["rev-parse", "HEAD^{tree}"]);

    let mobile = repo.join("mobile");
    let backend = repo.join("backend");

    assert_eq!(bazel_delta::git::git_workspace_prefix(repo).as_deref(), Some(""));
    assert_eq!(
        bazel_delta::git::git_workspace_prefix(&mobile).as_deref(),
        Some("mobile")
    );
    assert_eq!(
        bazel_delta::git::git_workspace_prefix(&backend).as_deref(),
        Some("backend")
    );

    // 1. Fingerprints for `mobile/` and `backend/` MUST differ (while root stays unsuffixed).
    let root_fp = snapshot_flags_fingerprint_for_workspace(repo, true, Some("//:linux"));
    let mob_fp = snapshot_flags_fingerprint_for_workspace(&mobile, true, Some("//:linux"));
    let back_fp = snapshot_flags_fingerprint_for_workspace(&backend, true, Some("//:linux"));
    assert_eq!(root_fp, "cquery://:linux");
    assert_ne!(mob_fp, back_fp);
    assert_ne!(mob_fp, root_fp);

    let mob_idx_fp = index_flags_fingerprint_for_workspace(&mobile, "default", &[]);
    let back_idx_fp = index_flags_fingerprint_for_workspace(&backend, "default", &[]);
    assert_ne!(mob_idx_fp, back_idx_fp);

    // 2. A tree-addressed snapshot produced in `mobile/` MUST be Rejected when read in `backend/`!
    let mob_snap = Snapshot {
        entries: vec![],
        has_metadata: true,
        provenance: Some(SnapshotProvenance {
            base_sha: tree_sha.clone(),
            query_expr: "//...:*".into(),
            flags_hash: mob_fp.clone(),
            workspace_clean: true,
            partial_keep_going: false,
        }),
    };
    assert_eq!(
        admit_base_snapshot(&mobile, &mob_snap, &head_sha, "//...:*", &mob_fp),
        SnapshotAdmission::TrustedExact
    );
    assert!(matches!(
        admit_base_snapshot(&backend, &mob_snap, &head_sha, "//...:*", &back_fp),
        SnapshotAdmission::Rejected(_)
    ));

    // 3. `bazel-delta cache-key --kind tgr1 --tree` emits distinct keys for `mobile/` vs `backend/`!
    let key_for = |ws: &Path| {
        let out = Command::new(bazel_delta_bin())
            .args([
                "cache-key",
                "--kind",
                "tgr1",
                "--tree",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--ref",
                &head_sha,
                "--platform",
                "//:linux_x86_64",
            ])
            .output()
            .expect("run cache-key");
        assert!(
            out.status.success(),
            "cache-key failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    let mob_key = key_for(&mobile);
    let back_key = key_for(&backend);
    assert!(mob_key.ends_with(&format!("-tree-{tree_sha}")), "got {mob_key}");
    assert!(back_key.ends_with(&format!("-tree-{tree_sha}")), "got {back_key}");
    assert_ne!(
        mob_key, back_key,
        "sibling nested workspaces sharing HEAD^{{tree}} must produce distinct cache keys"
    );

    // P1-20: Sanitizer-colliding config strings (`linux/foo`, `linux:foo`, `linux-foo`) get distinct keys!
    let cfg_key = |cfg: &str| {
        let out = Command::new(bazel_delta_bin())
            .args([
                "cache-key",
                "--kind",
                "tgr1",
                "--tree",
                "--workspacePath",
                repo.to_str().unwrap(),
                "--flags-hash",
                cfg,
            ])
            .output()
            .expect("run cache-key");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    let k1 = cfg_key("linux/foo");
    let k2 = cfg_key("linux:foo");
    let k3 = cfg_key("linux-foo");
    assert_ne!(k1, k2);
    assert_ne!(k1, k3);
    assert_ne!(k2, k3);
    // P1-19: Default omitted `--ref` with `--tree` resolves uppercase `HEAD^{tree}` cleanly!
    assert!(k1.ends_with(&format!("-tree-{tree_sha}")), "got {k1}");
}

// ===========================================================================
// 2. Bazel `query` / `cquery` Boundary Axiom Contracts (AX-QUERY-01 .. AX-QUERY-05)
// ===========================================================================

#[test]
fn ax_query_01_noproto_flatten_selects_passed_and_preserves_selects() {
    let make_sel_target = |branch_cmd: &str| Target {
        r#type: Some(target_type::RULE),
        rule: Some(Rule {
            name: Some("//pkg:sel".into()),
            rule_class: Some("genrule".into()),
            attribute: vec![Attribute {
                name: Some("cmd".into()),
                selector_list: Some(SelectorList {
                    r#type: Some(2),
                    elements: vec![Selector {
                        entries: vec![SelectorEntry {
                            label: Some("//conditions:default".into()),
                            string_value: Some(branch_cmd.into()),
                            ..Default::default()
                        }],
                        ..Default::default()
                    }],
                }),
                ..Default::default()
            }],
            ..Default::default()
        }),
        ..Default::default()
    };

    #[cfg(unix)]
    {
        let tmp = TempDir::new().unwrap();
        let mut wire1 = Vec::new();
        encode_streamed_target(&make_sel_target("echo v1 > $@"), &mut wire1);
        let (fake_bazel, argv_log) = write_fake_bazel(tmp.path(), "fake_bazel_q1", &wire1, 0);

        let g1 = query_build_graph(&BazelQueryOptions {
            bazel_bin: fake_bazel.to_string_lossy().into_owned(),
            workspace_path: tmp.path().to_path_buf(),
            query_expression: "//pkg:*".into(),
            ..Default::default()
        })
        .expect("query_build_graph with fake bazel");

        let logged = fs::read_to_string(&argv_log).unwrap();
        let args: Vec<&str> = logged.lines().collect();
        assert!(
            args.contains(&"--noproto:flatten_selects"),
            "query_build_graph MUST pass --noproto:flatten_selects, got {args:?}"
        );
        assert!(args.contains(&"--output=streamed_proto"));
        assert!(args.contains(&"--order_output=no"));

        let mut wire2 = Vec::new();
        encode_streamed_target(&make_sel_target("echo v2 > $@"), &mut wire2);
        let mut r2 = StreamedProtoReader::new(Cursor::new(wire2));
        let g2 = BuildGraph::from_streamed_proto(&mut r2, Some(tmp.path())).unwrap();

        let h1 = compute_graph_hashes(&g1, &HashConfig::default()).unwrap();
        let h2 = compute_graph_hashes(&g2, &HashConfig::default()).unwrap();
        let id1 = g1.node_by_label("//pkg:sel").unwrap();
        let id2 = g2.node_by_label("//pkg:sel").unwrap();
        assert_ne!(
            h1.node_hashes[id1.0 as usize],
            h2.node_hashes[id2.0 as usize],
            "editing a select() branch must change target Merkle hash"
        );
    }
}

#[test]
fn ax_query_02_skylark_environment_hash_code_sensitivity() {
    let build_graph = |env_hash: Option<&str>| {
        let mut wire = Vec::new();
        encode_streamed_target(
            &Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//pkg:custom".into()),
                    rule_class: Some("my_starlark_rule".into()),
                    skylark_environment_hash_code: env_hash.map(str::to_owned),
                    ..Default::default()
                }),
                ..Default::default()
            },
            &mut wire,
        );
        encode_streamed_target(
            &Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//app:consumer".into()),
                    rule_class: Some("rust_binary".into()),
                    rule_input: vec!["//pkg:custom".into()],
                    ..Default::default()
                }),
                ..Default::default()
            },
            &mut wire,
        );
        encode_streamed_target(
            &Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//other:unrelated".into()),
                    rule_class: Some("rust_library".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            &mut wire,
        );
        let mut reader = StreamedProtoReader::new(Cursor::new(wire));
        let g = BuildGraph::from_streamed_proto(&mut reader, None).unwrap();
        let h = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
        (g, h)
    };

    let (g1, h1) = build_graph(Some("env_hash_v1"));
    let (g2, h2) = build_graph(Some("env_hash_v2"));
    let (g3, h3) = build_graph(None);

    let hash_of = |g: &BuildGraph, h: &bazel_delta::hasher::GraphHashes, lbl: &str| {
        h.node_hashes[g.node_by_label(lbl).unwrap().0 as usize]
    };

    assert_ne!(hash_of(&g1, &h1, "//pkg:custom"), hash_of(&g2, &h2, "//pkg:custom"));
    assert_ne!(hash_of(&g1, &h1, "//pkg:custom"), hash_of(&g3, &h3, "//pkg:custom"));
    assert_ne!(
        hash_of(&g1, &h1, "//app:consumer"),
        hash_of(&g2, &h2, "//app:consumer"),
        "transitive dependent must propagate skylark_environment_hash_code change"
    );
    assert_eq!(
        hash_of(&g1, &h1, "//other:unrelated"),
        hash_of(&g2, &h2, "//other:unrelated"),
        "unrelated target must remain unchanged"
    );
}

#[test]
fn ax_query_03_relative_locations_resolved_under_workspace_root() {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    write_rel(ws, "pkg/data.txt", b"content_v1\n");

    let build = || {
        let mut wire = Vec::new();
        encode_streamed_target(
            &Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some("//pkg:data.txt".into()),
                    // Relative location emitted under `--relative_locations=true`
                    location: Some("pkg/data.txt:1:1".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            &mut wire,
        );
        let mut reader = StreamedProtoReader::new(Cursor::new(wire));
        BuildGraph::from_streamed_proto(&mut reader, Some(ws)).unwrap()
    };

    let g1 = build();
    let src_id = g1.node_by_label("//pkg:data.txt").unwrap();
    assert_eq!(
        g1.nodes[src_id.0 as usize].source_path.as_deref(),
        Some(ws.join("pkg/data.txt").as_path()),
        "relative location must resolve under workspace_root"
    );
    let h1 = compute_graph_hashes(&g1, &HashConfig::default()).unwrap();
    assert_eq!(h1.files_hashed, 1);
    assert_eq!(h1.files_missing, 0);

    write_rel(ws, "pkg/data.txt", b"content_v2\n");
    let g2 = build();
    let h2 = compute_graph_hashes(&g2, &HashConfig::default()).unwrap();
    assert_ne!(
        h1.node_hashes[src_id.0 as usize],
        h2.node_hashes[g2.node_by_label("//pkg:data.txt").unwrap().0 as usize],
        "resolved relative source file edit must invalidate Merkle hash"
    );
}

#[test]
fn ax_query_04_partial_keep_going_exit3_provenance_tagging() {
    #[cfg(unix)]
    {
        let tmp = TempDir::new().unwrap();
        let mut wire = Vec::new();
        encode_streamed_target(
            &Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//pkg:ok".into()),
                    rule_class: Some("rust_library".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            &mut wire,
        );
        let (fake_bazel, _) = write_fake_bazel(tmp.path(), "fake_bazel_exit3", &wire, 3);

        // Without --keep_going, exit 3 MUST fail closed.
        let strict_res = query_build_graph(&BazelQueryOptions {
            bazel_bin: fake_bazel.to_string_lossy().into_owned(),
            workspace_path: tmp.path().to_path_buf(),
            keep_going: false,
            ..Default::default()
        });
        assert!(strict_res.is_err(), "exit code 3 without --keep_going must fail");

        // With --keep_going, exit 3 succeeds AND tags `graph.partial_keep_going == true`.
        let g = query_build_graph(&BazelQueryOptions {
            bazel_bin: fake_bazel.to_string_lossy().into_owned(),
            workspace_path: tmp.path().to_path_buf(),
            keep_going: true,
            ..Default::default()
        })
        .expect("exit code 3 with --keep_going should return partial graph");
        assert!(g.partial_keep_going, "partial_keep_going must be true on exit 3");

        let hashes = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
        let sha = "1111111111111111111111111111111111111111";
        let mut partial_snap = Snapshot::from_graph(&g, &hashes, true);
        partial_snap.provenance = Some(SnapshotProvenance {
            base_sha: sha.into(),
            query_expr: "//...:*".into(),
            flags_hash: "query:default".into(),
            workspace_clean: true,
            partial_keep_going: g.partial_keep_going,
        });
        let snap_path = tmp.path().join("partial.bdlt");
        partial_snap
            .write_to_path_atomic(&snap_path, SnapshotFormat::Binary)
            .unwrap();
        let reloaded = Snapshot::read_from_path(&snap_path).unwrap();
        assert!(reloaded.provenance.as_ref().unwrap().partial_keep_going);
        assert!(
            !reloaded.provenance_matches(sha, "//...:*", "query:default"),
            "partial_keep_going snapshot MUST NOT pass provenance_matches"
        );

        let mut clean_snap = partial_snap.clone();
        clean_snap.provenance.as_mut().unwrap().partial_keep_going = false;
        assert!(clean_snap.provenance_matches(sha, "//...:*", "query:default"));
    }
}

#[test]
fn ax_query_05_ten_byte_varint_overflow_rejection() {
    // 1. 10-byte varint with 10th byte = 0x02 (bit 64 set -> u64 overflow).
    let ten_byte_overflow = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02];
    // 2. 11-byte varint (exceeds 64-bit base-128 limit).
    let eleven_byte = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01];
    // 3. Truncated varint (continuation bit set at EOF).
    let truncated = [0x80, 0x80];
    // 4. Valid varint encoding 300 MiB (exceeds both 64 MiB query cap and 256 MiB aquery cap).
    let mut oversized_len = Vec::new();
    prost::encoding::encode_varint(300 * 1024 * 1024u64, &mut oversized_len);

    for (label, payload, expected_kind) in [
        ("10-byte overflow", &ten_byte_overflow[..], io::ErrorKind::InvalidData),
        ("11-byte varint", &eleven_byte[..], io::ErrorKind::InvalidData),
        ("truncated varint", &truncated[..], io::ErrorKind::UnexpectedEof),
        ("oversized frame", &oversized_len[..], io::ErrorKind::InvalidData),
    ] {
        let e1 = StreamedProtoReader::new(Cursor::new(payload))
            .next_target()
            .expect_err(&format!("StreamedProtoReader must reject {label}"));
        assert_eq!(e1.kind(), expected_kind, "StreamedProtoReader ({label}): {e1}");

        let e2 = StreamedCqueryReader::new(Cursor::new(payload))
            .next_result()
            .expect_err(&format!("StreamedCqueryReader must reject {label}"));
        assert_eq!(e2.kind(), expected_kind, "StreamedCqueryReader ({label}): {e2}");

        let e3 = StreamedAqueryReader::new(Cursor::new(payload))
            .next_container()
            .expect_err(&format!("StreamedAqueryReader must reject {label}"));
        assert_eq!(e3.kind(), expected_kind, "StreamedAqueryReader ({label}): {e3}");
    }
}

// ===========================================================================
// 3. Bazel `aquery` Boundary Axiom Contracts (AX-AQUERY-01 .. AX-AQUERY-05)
// ===========================================================================

#[test]
fn ax_aquery_01_noinclude_artifacts_rejected() {
    #[cfg(unix)]
    {
        let tmp = TempDir::new().unwrap();
        let (no_bazel, called_marker) = write_fail_if_called_bazel(tmp.path(), "aquery_no_call");

        for bad_flag in ["--noinclude_artifacts", "--include_artifacts=false"] {
            let res = query_action_index(
                no_bazel.to_str().unwrap(),
                tmp.path(),
                "//...",
                true,
                &[bad_flag.to_string()],
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                "default",
            );
            assert!(res.is_err(), "query_action_index must reject {bad_flag}");
            assert!(
                !called_marker.exists(),
                "must fail before spawning bazel for {bad_flag}"
            );
        }

        // Authoritative `--include_artifacts` must be appended AFTER caller flags.
        let payload = encode_aquery_container(&make_simple_aquery_container("//p:t", "p/a.cc", "bazel-out/a.o"));
        let (fake_bazel, argv_log) = write_fake_bazel(tmp.path(), "aquery_ok", &payload, 0);
        let _idx = query_action_index(
            fake_bazel.to_str().unwrap(),
            tmp.path(),
            "//...",
            true,
            &["--config=ci".to_string()],
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "default",
        )
        .expect("valid query_action_index");
        let logged = fs::read_to_string(&argv_log).unwrap();
        let args: Vec<&str> = logged.lines().collect();
        let pos_cfg = args.iter().position(|&a| a == "--config=ci").unwrap();
        let pos_inc = args.iter().position(|&a| a == "--include_artifacts").unwrap();
        assert!(
            pos_inc > pos_cfg,
            "--include_artifacts must be placed after caller extra_flags: {args:?}"
        );
    }
}

#[test]
fn ax_aquery_02_noinclude_pruned_inputs_conflict_rejected() {
    #[cfg(unix)]
    {
        let tmp = TempDir::new().unwrap();
        let (no_bazel, called_marker) = write_fail_if_called_bazel(tmp.path(), "aquery_pruned_conflict");

        for bad_flag in ["--noinclude_pruned_inputs", "--include_pruned_inputs=false"] {
            let res = query_action_index(
                no_bazel.to_str().unwrap(),
                tmp.path(),
                "//...",
                true,
                &[bad_flag.to_string()],
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                "default",
            );
            assert!(
                res.is_err(),
                "query_action_index(include_pruned_inputs=true) must reject {bad_flag}"
            );
            assert!(!called_marker.exists());
        }

        let payload = encode_aquery_container(&make_simple_aquery_container("//p:t", "p/a.cc", "bazel-out/a.o"));
        let (fake_bazel, argv_log) = write_fake_bazel(tmp.path(), "aquery_pruned_ok", &payload, 0);

        let idx_declared = query_action_index(
            fake_bazel.to_str().unwrap(),
            tmp.path(),
            "//...",
            true,
            &["-c".to_string(), "opt".to_string()],
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "default",
        )
        .unwrap();
        assert!(idx_declared.includes_declared_inputs);

        let idx_pruned = query_action_index(
            fake_bazel.to_str().unwrap(),
            tmp.path(),
            "//...",
            false,
            &[],
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "default",
        )
        .unwrap();
        assert!(!idx_pruned.includes_declared_inputs);

        let logged = fs::read_to_string(&argv_log).unwrap();
        let runs: Vec<&str> = logged.split("---\n").filter(|s| !s.is_empty()).collect();
        assert_eq!(runs.len(), 2);
        let run1: Vec<&str> = runs[0].lines().collect();
        let run2: Vec<&str> = runs[1].lines().collect();
        let pos_opt = run1.iter().position(|&a| a == "opt").unwrap();
        let pos_inc = run1.iter().position(|&a| a == "--include_pruned_inputs").unwrap();
        assert!(pos_inc > pos_opt, "--include_pruned_inputs must follow caller flags");
        assert!(run2.contains(&"--noinclude_pruned_inputs"));
    }
}

#[test]
fn ax_aquery_03_canonical_main_repo_double_at_normalization() {
    let container = ActionGraphContainer {
        path_fragments: vec![
            PathFragment { id: 1, label: "pkg".into(), parent_id: 0 },
            PathFragment { id: 2, label: "sub".into(), parent_id: 1 },
            PathFragment { id: 3, label: "main.cc".into(), parent_id: 2 },
            PathFragment { id: 4, label: "solo.cc".into(), parent_id: 0 },
            PathFragment { id: 5, label: "app.o".into(), parent_id: 2 },
            PathFragment { id: 6, label: "solo.o".into(), parent_id: 0 },
        ],
        artifacts: vec![
            AqueryArtifact { id: 10, path_fragment_id: 3, is_tree_artifact: false },
            AqueryArtifact { id: 11, path_fragment_id: 4, is_tree_artifact: false },
            AqueryArtifact { id: 12, path_fragment_id: 5, is_tree_artifact: false },
            AqueryArtifact { id: 13, path_fragment_id: 6, is_tree_artifact: false },
        ],
        dep_set_of_files: vec![
            DepSetOfFiles { id: 20, transitive_dep_set_ids: vec![], direct_artifact_ids: vec![10] },
            DepSetOfFiles { id: 21, transitive_dep_set_ids: vec![], direct_artifact_ids: vec![11] },
        ],
        targets: vec![
            AqueryTarget { id: 30, label: "@@//pkg/sub:app".into(), rule_class_id: 1 },
            AqueryTarget { id: 31, label: "@//solo".into(), rule_class_id: 1 },
        ],
        actions: vec![
            AqueryAction {
                target_id: 30,
                mnemonic: "CppCompile".into(),
                input_dep_set_ids: vec![20],
                output_ids: vec![12],
                primary_output_id: 12,
                ..Default::default()
            },
            AqueryAction {
                target_id: 31,
                mnemonic: "CppCompile".into(),
                input_dep_set_ids: vec![21],
                output_ids: vec![13],
                primary_output_id: 13,
                ..Default::default()
            },
        ],
        ..Default::default()
    };

    let wire = encode_aquery_container(&container);
    let idx = InvertedActionIndex::from_streamed_proto(Cursor::new(wire), "sha0", "default").unwrap();

    assert!(idx.known_packages.contains("pkg/sub"));
    assert!(idx.known_packages.contains("solo"));

    let (_, hits_app) = idx.query_impacted(&["pkg/sub/main.cc"], &FxHashSet::default());
    assert_eq!(hits_app, BTreeSet::from(["//pkg/sub:app".to_string()]));

    let (_, hits_solo) = idx.query_impacted(&["solo.cc"], &FxHashSet::default());
    assert_eq!(hits_solo, BTreeSet::from(["//solo:solo".to_string()]));
}

#[test]
fn ax_aquery_04_overlay_and_scoped_patch_preserve_tree_artifacts_and_downgrade_cert() {
    // Part (a): `attach_declared_overlay` preserves BOTH workspace source TreeArtifacts
    // (`app/src_tree`) and generated TreeArtifacts (`bazel-out/gen_tree` produced by `//gen:tree`)
    // for a widened `discovers_inputs` action through `Skr1Index -> Tgr1Index` contraction.
    let pruned_c = ActionGraphContainer {
        path_fragments: vec![
            PathFragment { id: 1, label: "app/main.cc".into(), parent_id: 0 },
            PathFragment { id: 2, label: "bazel-out/app/main.o".into(), parent_id: 0 },
            PathFragment { id: 3, label: "gen/spec.txt".into(), parent_id: 0 },
            PathFragment { id: 4, label: "bazel-out/gen_tree".into(), parent_id: 0 },
        ],
        artifacts: vec![
            AqueryArtifact { id: 10, path_fragment_id: 1, is_tree_artifact: false },
            AqueryArtifact { id: 11, path_fragment_id: 2, is_tree_artifact: false },
            AqueryArtifact { id: 12, path_fragment_id: 3, is_tree_artifact: false },
            AqueryArtifact { id: 13, path_fragment_id: 4, is_tree_artifact: true },
        ],
        dep_set_of_files: vec![
            DepSetOfFiles {
                id: 20,
                transitive_dep_set_ids: vec![],
                direct_artifact_ids: vec![10],
            },
            DepSetOfFiles {
                id: 21,
                transitive_dep_set_ids: vec![],
                direct_artifact_ids: vec![12],
            },
        ],
        targets: vec![
            AqueryTarget { id: 30, label: "//app:bin".into(), rule_class_id: 1 },
            AqueryTarget { id: 31, label: "//gen:tree".into(), rule_class_id: 1 },
        ],
        actions: vec![
            AqueryAction {
                target_id: 30,
                mnemonic: "CppCompile".into(),
                discovers_inputs: true,
                input_dep_set_ids: vec![20],
                output_ids: vec![11],
                primary_output_id: 11,
                ..Default::default()
            },
            AqueryAction {
                target_id: 31,
                mnemonic: "GenTree".into(),
                discovers_inputs: false,
                input_dep_set_ids: vec![21],
                output_ids: vec![13],
                primary_output_id: 13,
                ..Default::default()
            },
        ],
        ..Default::default()
    };
    let declared_c = ActionGraphContainer {
        path_fragments: vec![
            PathFragment { id: 1, label: "app/main.cc".into(), parent_id: 0 },
            PathFragment { id: 2, label: "bazel-out/app/main.o".into(), parent_id: 0 },
            PathFragment { id: 3, label: "app/src_tree".into(), parent_id: 0 },
            PathFragment { id: 4, label: "bazel-out/gen_tree".into(), parent_id: 0 },
        ],
        artifacts: vec![
            AqueryArtifact { id: 10, path_fragment_id: 1, is_tree_artifact: false },
            AqueryArtifact { id: 11, path_fragment_id: 2, is_tree_artifact: false },
            AqueryArtifact { id: 12, path_fragment_id: 3, is_tree_artifact: true },
            AqueryArtifact { id: 13, path_fragment_id: 4, is_tree_artifact: true },
        ],
        dep_set_of_files: vec![DepSetOfFiles {
            id: 20,
            transitive_dep_set_ids: vec![],
            direct_artifact_ids: vec![10, 12, 13],
        }],
        targets: vec![AqueryTarget { id: 30, label: "//app:bin".into(), rule_class_id: 1 }],
        actions: vec![AqueryAction {
            target_id: 30,
            mnemonic: "CppCompile".into(),
            discovers_inputs: true,
            input_dep_set_ids: vec![20],
            output_ids: vec![11],
            primary_output_id: 11,
            ..Default::default()
        }],
        ..Default::default()
    };

    let mut base = InvertedActionIndex::from_streamed_proto(
        Cursor::new(encode_aquery_container(&pruned_c)),
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "linux",
    )
    .unwrap();
    let declared = InvertedActionIndex::from_streamed_proto(
        Cursor::new(encode_aquery_container(&declared_c)),
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "linux",
    )
    .unwrap();
    base.attach_declared_overlay(&declared);
    assert!(
        base.tree_artifact_prefixes
            .iter()
            .any(|(p, _)| p == "app/src_tree"),
        "attach_declared_overlay must preserve source TreeArtifact prefix"
    );
    assert!(
        base.tree_artifact_prefixes
            .iter()
            .any(|(p, _)| p == "bazel-out/gen_tree"),
        "attach_declared_overlay must preserve generated TreeArtifact prefix"
    );

    // Stale drift on `app/main.cc` widens `//app:bin`; BOTH a source-tree child edit
    // (`app/src_tree/sub/h.h`) AND an upstream producer input (`gen/spec.txt` -> `bazel-out/gen_tree`)
    // MUST reach `//app:bin` through TGR1 contraction.
    let tgr_with_ov = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&base, None));
    let drift = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("app/main.cc").unwrap(),
    }];
    for pr_path in ["app/src_tree/sub/h.h", "gen/spec.txt"] {
        let pr_tree = [CanonicalChange {
            kind: ChangeKind::Modified,
            path: CanonicalPath::parse(pr_path).unwrap(),
        }];
        match tgr_with_ov.eval_raw(&Tgr1EvalRequest {
            base_sha: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            pr_flags_hash: "linux",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&drift),
            pr_changes: &pr_tree,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        }) {
            Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
                let labels: Vec<&str> = raw_target_ids
                    .iter()
                    .map(|&id| tgr_with_ov.targets()[id as usize].label.as_str())
                    .collect();
                assert!(
                    labels.contains(&"//app:bin"),
                    "TGR1 must reach //app:bin via overlay TreeArtifact for {pr_path}, got {labels:?}"
                );
            }
            other => panic!(
                "expected Resolved hitting //app:bin via overlay TreeArtifact for {pr_path}, got {other:?}"
            ),
        }
    }

    // Without declared overlay, stale drift hitting a discovering target MUST fail closed.
    let pruned_only = InvertedActionIndex::from_streamed_proto(
        Cursor::new(encode_aquery_container(&pruned_c)),
        "cccccccccccccccccccccccccccccccccccccccc",
        "linux",
    )
    .unwrap();
    let tgr_no_ov = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&pruned_only, None));
    let drift_no_ov = tgr_no_ov.eval_raw(&Tgr1EvalRequest {
        base_sha: "dddddddddddddddddddddddddddddddddddddddd",
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&drift),
        pr_changes: &[CanonicalChange {
            kind: ChangeKind::Modified,
            path: CanonicalPath::parse("app/other.h").unwrap(),
        }],
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    });
    assert!(
        matches!(drift_no_ov, Skr1RawOutcome::Fallback(_)),
        "stale drift on discovering target without declared overlay must fail closed, got {drift_no_ov:?}"
    );
}

#[test]
fn ax_aquery_05_deps_external_action_intermediaries_preserved() {
    // Chain: main source `pkg/in.txt` -> external action `@@ext_tool+//:codegen` -> `//app:bin`.
    let chain = ActionGraphContainer {
        path_fragments: vec![
            PathFragment { id: 1, label: "pkg/in.txt".into(), parent_id: 0 },
            PathFragment { id: 2, label: "bazel-out/ext/gen.rs".into(), parent_id: 0 },
            PathFragment { id: 3, label: "bazel-out/app/bin".into(), parent_id: 0 },
        ],
        artifacts: vec![
            AqueryArtifact { id: 10, path_fragment_id: 1, is_tree_artifact: false },
            AqueryArtifact { id: 11, path_fragment_id: 2, is_tree_artifact: false },
            AqueryArtifact { id: 12, path_fragment_id: 3, is_tree_artifact: false },
        ],
        dep_set_of_files: vec![
            DepSetOfFiles { id: 20, transitive_dep_set_ids: vec![], direct_artifact_ids: vec![10] },
            DepSetOfFiles { id: 21, transitive_dep_set_ids: vec![], direct_artifact_ids: vec![11] },
        ],
        targets: vec![
            AqueryTarget { id: 30, label: "@@ext_tool+//:codegen".into(), rule_class_id: 1 },
            AqueryTarget { id: 31, label: "//app:bin".into(), rule_class_id: 2 },
        ],
        actions: vec![
            AqueryAction {
                target_id: 30,
                mnemonic: "ExtCodegen".into(),
                input_dep_set_ids: vec![20],
                output_ids: vec![11],
                primary_output_id: 11,
                ..Default::default()
            },
            AqueryAction {
                target_id: 31,
                mnemonic: "Rustc".into(),
                input_dep_set_ids: vec![21],
                output_ids: vec![12],
                primary_output_id: 12,
                ..Default::default()
            },
        ],
        ..Default::default()
    };

    let wire = encode_aquery_container(&chain);
    let sha = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let mut aidx = InvertedActionIndex::from_streamed_proto(Cursor::new(&wire), sha, "default").unwrap();
    aidx.includes_declared_inputs = true;

    let (_, aq_targets) = aidx.query_impacted(&["pkg/in.txt"], &FxHashSet::default());
    assert!(aq_targets.contains("//app:bin"));

    let skr1 = Skr1Index::from_action_index(&aidx, None);
    let tgr1 = Tgr1Index::from_skr1(&skr1);
    let pr = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("pkg/in.txt").unwrap(),
    }];
    let req = Tgr1EvalRequest {
        base_sha: sha,
        pr_flags_hash: "default",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &pr,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    };
    match tgr1.eval_raw(&req) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            let labels: BTreeSet<&str> = raw_target_ids
                .iter()
                .map(|&id| tgr1.targets()[id as usize].label.as_str())
                .collect();
            assert!(
                labels.contains("//app:bin"),
                "TGR1 contraction must preserve main -> external -> main chain, got {labels:?}"
            );
        }
        other => panic!("expected Resolved TGR1, got {other:?}"),
    }
    assert!(
        tgr1.explain_path("pkg/in.txt", "//app:bin").is_some(),
        "TGR1 explain_path must trace through contracted external intermediary"
    );

    // Also verify `bazel-delta index-skr1` wraps `--query //...` into `deps(//...)` on the wire.
    #[cfg(unix)]
    {
        let ws_tmp = TempDir::new().unwrap();
        let ws = ws_tmp.path();
        init_git_repo(ws);
        write_rel(ws, "pkg/in.txt", b"hello\n");
        git_run(ws, &["add", "."]);
        git_run(ws, &["commit", "-m", "init"]);

        let tool_dir = TempDir::new().unwrap();
        let (fake_bazel, argv_log) = write_fake_bazel(tool_dir.path(), "aquery_deps", &wire, 0);
        let out_tgr1 = tool_dir.path().join("out.tgr1");

        let out = Command::new(bazel_delta_bin())
            .args([
                "index-skr1",
                "--engine",
                "aquery",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--bazelPath",
                fake_bazel.to_str().unwrap(),
                "--query",
                "//...",
                "--no-query-meta",
                "--output",
                out_tgr1.to_str().unwrap(),
            ])
            .output()
            .expect("run index-skr1");
        assert!(
            out.status.success(),
            "index-skr1 failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let logged = fs::read_to_string(&argv_log).unwrap();
        let args: Vec<&str> = logged.lines().collect();
        assert!(
            args.contains(&"deps(//...)"),
            "index-skr1 MUST wrap plain query `//...` in `deps(//...)`, got {args:?}"
        );
    }
}

// ===========================================================================
// 4. Filesystem & Stat-Cache Boundary Axiom Contracts (AX-FS-01 .. AX-FS-04)
// ===========================================================================

#[test]
fn ax_fs_01_bdlc_v3_ctime_dev_same_size_restored_mtime_invalidation() {
    let tmp = TempDir::new().unwrap();
    let f = tmp.path().join("same_size.txt");
    let cache_path = tmp.path().join("stat.bdlc");

    let fixed_mtime = UNIX_EPOCH + Duration::from_secs(1_700_000_000);
    fs::write(&f, b"AAAA").unwrap();
    File::options()
        .write(true)
        .open(&f)
        .unwrap()
        .set_modified(fixed_mtime)
        .unwrap();

    let mut cache = FileHashCache::default();
    let (h1, key1, hit1) = cache.hash_or_get(&f).unwrap();
    assert!(!hit1);
    let key1 = key1.expect("regular file must produce FileStatKey");
    cache.insert(&f, key1, h1);
    cache.save(&cache_path).unwrap();

    let loaded = FileHashCache::load(&cache_path);
    let (h1_cached, _, hit_same) = loaded.hash_or_get(&f).unwrap();
    assert!(hit_same);
    assert_eq!(h1, h1_cached);

    // Wait briefly so POSIX `ctime_ns` strictly advances, then overwrite with SAME size
    // and restore the exact original `mtime`.
    std::thread::sleep(Duration::from_millis(15));
    fs::write(&f, b"BBBB").unwrap();
    File::options()
        .write(true)
        .open(&f)
        .unwrap()
        .set_modified(fixed_mtime)
        .unwrap();

    let (h2, key2, hit_after) = loaded.hash_or_get(&f).unwrap();
    let key2 = key2.unwrap();
    assert_eq!(key1.size, key2.size, "size must be identical");
    assert_eq!(key1.mtime_ns, key2.mtime_ns, "mtime must be restored");
    #[cfg(unix)]
    {
        assert_ne!(key1.ctime_ns, key2.ctime_ns, "ctime_ns must advance on rewrite");
        assert!(
            !hit_after,
            "BDLC v3 MUST miss when ctime_ns changes despite identical size & restored mtime"
        );
        assert_ne!(h1, h2);
    }

    // Explicitly verify `dev` mismatch invalidates cache across BDLC v3 save/load roundtrip.
    let mut dev_mismatch_cache = FileHashCache::default();
    let mut bad_dev_key = key2;
    bad_dev_key.dev ^= 1;
    dev_mismatch_cache.insert(&f, bad_dev_key, [0xAA; 32]);
    let dev_cache_path = tmp.path().join("dev.bdlc");
    dev_mismatch_cache.save(&dev_cache_path).unwrap();
    let dev_loaded = FileHashCache::load(&dev_cache_path);
    let (h3, _, hit_dev) = dev_loaded.hash_or_get(&f).unwrap();
    assert!(!hit_dev, "BDLC v3 MUST miss when dev differs");
    assert_eq!(h3, h2);

    // Symlinks MUST bypass stat cache (never return a FileStatKey or cache hit).
    #[cfg(unix)]
    {
        let link = tmp.path().join("link.txt");
        std::os::unix::fs::symlink(&f, &link).unwrap();
        let (_, link_key, link_hit) = dev_loaded.hash_or_get(&link).unwrap();
        assert!(link_key.is_none());
        assert!(!link_hit);
    }
}

#[test]
fn ax_fs_02_hash_file_symlink_dir_exec_bit_and_depth_cap() {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let tmp = TempDir::new().unwrap();

        // 1. Regular file exec-bit sensitivity (0o644 vs 0o755).
        let script = tmp.path().join("tool.sh");
        fs::write(&script, b"#!/bin/sh\necho hi\n").unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o644)).unwrap();
        let h_nonexec = hash_file(&script).unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
        let h_exec = hash_file(&script).unwrap();
        assert_ne!(h_nonexec, h_exec, "regular file exec-bit must change hash");

        // 2. Symlink-to-file exec-bit sensitivity.
        let file_link = tmp.path().join("tool_link.sh");
        symlink(&script, &file_link).unwrap();
        let hl_exec = hash_file(&file_link).unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o644)).unwrap();
        let hl_nonexec = hash_file(&file_link).unwrap();
        assert_ne!(hl_exec, hl_nonexec, "symlink referent exec-bit must change hash");

        // 3. Symlink-to-directory recursive content sensitivity.
        let dir_target = tmp.path().join("real_dir");
        write_rel(&dir_target, "sub/data.txt", b"v1");
        let dir_link = tmp.path().join("dir_link");
        symlink(&dir_target, &dir_link).unwrap();
        let hd1 = hash_file(&dir_link).unwrap();
        write_rel(&dir_target, "sub/data.txt", b"v2");
        let hd2 = hash_file(&dir_link).unwrap();
        assert_ne!(hd1, hd2, "editing file inside symlinked dir must change hash");

        // 4. Dangling vs live symlink distinction.
        let missing_target = tmp.path().join("ephemeral.txt");
        let dangling = tmp.path().join("dangling_link");
        symlink(&missing_target, &dangling).unwrap();
        let h_dang = hash_file(&dangling).unwrap();
        fs::write(&missing_target, b"now alive").unwrap();
        let h_live = hash_file(&dangling).unwrap();
        assert_ne!(h_dang, h_live, "dangling vs live symlink must differ");

        // 5. Symlink directory cycle fails closed without stack overflow (OS ELOOP or depth cap).
        let cyc_dir = tmp.path().join("cycle_root");
        fs::create_dir_all(&cyc_dir).unwrap();
        symlink(&cyc_dir, cyc_dir.join("self_loop")).unwrap();
        let err = hash_file(&cyc_dir).expect_err("symlink directory cycle must fail closed");
        assert!(
            err.kind() == io::ErrorKind::InvalidData || matches!(err.raw_os_error(), Some(40 | 62)),
            "expected InvalidData or OS ELOOP on symlink cycle, got {err:?}"
        );

        // 6. Deep nested directory (> MAX_SYMLINK_DIR_DEPTH = 64) hits depth cap cleanly without stack overflow.
        let mut deep_dir = tmp.path().join("deep_root");
        let deep_root = deep_dir.clone();
        for i in 0..68 {
            deep_dir.push(format!("d{i}"));
        }
        fs::create_dir_all(&deep_dir).unwrap();
        fs::write(deep_dir.join("leaf.txt"), b"x").unwrap();
        let deep_err = hash_file(&deep_root).expect_err("nesting > 64 must hit depth cap");
        assert_eq!(deep_err.kind(), io::ErrorKind::InvalidData);
    }
}

#[test]
fn ax_fs_03_dir_component_and_multihop_symlink_aliasing() {
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let tmp = TempDir::new().unwrap();
        let ws = tmp.path();

        // Case A: directory-component symlink `p/vendor -> ../shared`, file `shared/input.txt`.
        write_rel(ws, "shared/input.txt", b"shared_data\n");
        fs::create_dir_all(ws.join("p")).unwrap();
        symlink("../shared", ws.join("p/vendor")).unwrap();

        // Case B: multi-hop symlink chain `p/input -> ../links/current -> ../data/a.txt`.
        write_rel(ws, "data/a.txt", b"multihop_data\n");
        fs::create_dir_all(ws.join("links")).unwrap();
        symlink("../data/a.txt", ws.join("links/current")).unwrap();
        symlink("../links/current", ws.join("p/input")).unwrap();

        let mut g = BuildGraph::with_capacity(4);
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some("//p:vendor/input.txt".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            Some(ws),
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some("//p:input".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            Some(ws),
        );
        g.resolve_source_stubs_and_symlinks(Some(ws));

        let vendor_node = g.node_by_label("//p:vendor/input.txt").unwrap();
        assert!(
            g.source_nodes_for_path("shared/input.txt").contains(&vendor_node),
            "editing referent `shared/input.txt` must alias to `//p:vendor/input.txt`"
        );
        assert!(
            g.source_nodes_for_path("p/vendor").contains(&vendor_node),
            "retargeting dir symlink `p/vendor` must alias to `//p:vendor/input.txt`"
        );

        let chain_node = g.node_by_label("//p:input").unwrap();
        assert!(
            g.source_nodes_for_path("links/current").contains(&chain_node),
            "retargeting intermediate hop `links/current` must alias to `//p:input`"
        );
        assert!(
            g.source_nodes_for_path("data/a.txt").contains(&chain_node),
            "editing final referent `data/a.txt` must alias to `//p:input`"
        );
    }
}

#[test]
fn ax_fs_04_atomic_write_durability_no_temp_leak() {
    let tmp = TempDir::new().unwrap();
    let dir = tmp.path();

    let assert_no_tmp_files = |d: &Path| {
        for entry in fs::read_dir(d).unwrap() {
            let name = entry.unwrap().file_name().to_string_lossy().into_owned();
            assert!(
                !name.contains(".tmp."),
                "leaked temporary file in {}: {name}",
                d.display()
            );
        }
    };

    // 1. Snapshot (`BDLT` v4) atomic write + overwrite.
    let snap_path = dir.join("snap.bdlt");
    let mut s1 = Snapshot::default();
    s1.provenance = Some(SnapshotProvenance {
        base_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        query_expr: "//...:*".into(),
        flags_hash: "query:default".into(),
        workspace_clean: true,
        partial_keep_going: false,
    });
    s1.write_to_path_atomic(&snap_path, SnapshotFormat::Binary).unwrap();
    let mut s2 = s1.clone();
    s2.provenance.as_mut().unwrap().base_sha = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb".into();
    s2.write_to_path_atomic(&snap_path, SnapshotFormat::Binary).unwrap();
    let read_s = Snapshot::read_from_path(&snap_path).unwrap();
    assert_eq!(
        read_s.provenance.unwrap().base_sha,
        "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
    );
    assert_no_tmp_files(dir);

    // 2. FileHashCache (`BDLC` v3) atomic save + overwrite.
    let cache_path = dir.join("stat.bdlc");
    let sample = dir.join("sample.txt");
    fs::write(&sample, b"hello").unwrap();
    let mut c1 = FileHashCache::default();
    let (h, k, _) = c1.hash_or_get(&sample).unwrap();
    c1.insert(&sample, k.unwrap(), h);
    c1.save(&cache_path).unwrap();
    c1.save(&cache_path).unwrap();
    assert_eq!(FileHashCache::load(&cache_path).len(), 1);
    assert_no_tmp_files(dir);

    // 3. SKR1 and TGR1 atomic write + overwrite.
    let aidx = InvertedActionIndex::from_streamed_proto(
        Cursor::new(encode_aquery_container(&make_simple_aquery_container(
            "//p:t",
            "p/a.cc",
            "bazel-out/a.o",
        ))),
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "default",
    )
    .unwrap();
    let skr1 = Skr1Index::from_action_index(&aidx, None);
    let skr1_path = dir.join("rdeps.skr1");
    skr1.write_atomic(&skr1_path, true).unwrap();
    skr1.write_atomic(&skr1_path, true).unwrap();
    assert_eq!(
        ReverseIndex::read_from_path(&skr1_path).unwrap().format_name(),
        "SKR1"
    );

    let tgr1 = Tgr1Index::from_skr1(&skr1);
    let tgr1_path = dir.join("rdeps.tgr1");
    write_tgr1_atomic(&tgr1, &tgr1_path, true).unwrap();
    write_tgr1_atomic(&tgr1, &tgr1_path, true).unwrap();
    assert_eq!(
        ReverseIndex::read_from_path(&tgr1_path).unwrap().format_name(),
        "TGR1"
    );
    assert_no_tmp_files(dir);

    // 4. Failed rename onto an existing directory MUST return Err AND clean up temp file.
    let target_is_dir = dir.join("occupied_dir");
    fs::create_dir_all(&target_is_dir).unwrap();
    assert!(s1.write_to_path_atomic(&target_is_dir, SnapshotFormat::Binary).is_err());
    assert!(c1.save(&target_is_dir).is_err());
    assert!(skr1.write_atomic(&target_is_dir, false).is_err());
    assert!(write_tgr1_atomic(&tgr1, &target_is_dir, false).is_err());
    assert_no_tmp_files(dir);
}

// ===========================================================================
// 5. Config & Seed Boundary Axiom Contracts (AX-CFG-01 .. AX-CFG-03)
// ===========================================================================

#[test]
fn ax_cfg_01_order_sensitive_bazel_arg_fingerprinting() {
    #[cfg(unix)]
    {
        let ws_tmp = TempDir::new().unwrap();
        let ws = ws_tmp.path();
        init_git_repo(ws);
        write_rel(ws, "p/a.cc", b"int main(){return 0;}\n");
        git_run(ws, &["add", "."]);
        git_run(ws, &["commit", "-m", "init"]);
        let head_sha = git_run(ws, &["rev-parse", "HEAD"]);

        let tool_dir = TempDir::new().unwrap();
        let wire = encode_aquery_container(&make_simple_aquery_container(
            "//p:t",
            "p/a.cc",
            "bazel-out/a.o",
        ));
        let (fake_bazel, _) = write_fake_bazel(tool_dir.path(), "aquery_cfg", &wire, 0);

        let run_index = |out_name: &str, bazel_args: &[&str]| -> Tgr1Index {
            let out_path = tool_dir.path().join(out_name);
            let mut cmd = Command::new(bazel_delta_bin());
            cmd.args([
                "index-skr1",
                "--engine",
                "aquery",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--bazelPath",
                fake_bazel.to_str().unwrap(),
                "--no-query-meta",
                "--output",
                out_path.to_str().unwrap(),
            ]);
            for a in bazel_args {
                cmd.arg(format!("--bazel-arg={a}"));
            }
            let out = cmd.output().expect("run index-skr1");
            assert!(
                out.status.success(),
                "index-skr1 failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let rev = ReverseIndex::read_from_path(&out_path).unwrap();
            assert_eq!(rev.format_name(), "TGR1", "expected TGR1 output");
            rev.index
        };

        let t_opt_dbg = run_index("opt_dbg.tgr1", &["-c", "opt", "-c", "dbg"]);
        let t_dbg_opt = run_index("dbg_opt.tgr1", &["-c", "dbg", "-c", "opt"]);
        let t_opt_dbg_ui = run_index(
            "opt_dbg_ui.tgr1",
            &["-c", "opt", "-c", "dbg", "--color=yes", "--lockfile_mode=off", "--noshow_progress"],
        );

        assert!(t_opt_dbg.flags_hash().starts_with("args:"));
        assert_ne!(
            t_opt_dbg.flags_hash(), t_dbg_opt.flags_hash(),
            "order of --bazel-arg flags MUST change flags_hash (-c opt -c dbg != -c dbg -c opt)"
        );
        assert_eq!(
            t_opt_dbg.flags_hash(), t_opt_dbg_ui.flags_hash(),
            "non-semantic UI/lockfile flags must not alter flags_hash"
        );

        // Evaluating t_opt_dbg with t_dbg_opt's flags_hash MUST fail closed (Fallback).
        let pr = [CanonicalChange {
            kind: ChangeKind::Modified,
            path: CanonicalPath::parse("p/a.cc").unwrap(),
        }];
        let outcome = t_opt_dbg.eval_raw(&Tgr1EvalRequest {
            base_sha: &head_sha,
            pr_flags_hash: &t_dbg_opt.flags_hash(),
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&[]),
            pr_changes: &pr,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        });
        assert!(
            matches!(outcome, Skr1RawOutcome::Fallback(_)),
            "mismatched --bazel-arg fingerprint must force Fallback, got {outcome:?}"
        );
    }
}

#[test]
fn ax_cfg_02_bazelrc_import_try_import_comments_tabs_absent_cycles() {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();

    write_rel(
        ws,
        ".bazelrc",
        b"# import %workspace%/tools/commented_out.bazelrc\n\
          import\t%workspace%/tools/ci.bazelrc # trailing comment\n\
          try-import\t%workspace%/tools/optional_absent.bazelrc # absent on disk\n\
          import %workspace%/tools/cycle_a.bazelrc\n\
          import ../escape.bazelrc\n",
    );
    write_rel(ws, "tools/ci.bazelrc", b"build --features=thin_lto\n");
    write_rel(
        ws,
        "tools/cycle_a.bazelrc",
        b"import %workspace%/tools/cycle_b.bazelrc\n",
    );
    write_rel(
        ws,
        "tools/cycle_b.bazelrc",
        b"import %workspace%/tools/cycle_a.bazelrc\n",
    );

    let seeds = discover_default_seeds(ws);
    let seed_strs: BTreeSet<String> = seeds
        .iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();

    assert!(seed_strs.contains(".bazelrc"));
    assert!(seed_strs.contains("tools/ci.bazelrc"));
    assert!(
        seed_strs.contains("tools/optional_absent.bazelrc"),
        "absent try-import file MUST remain in default seeds: {seed_strs:?}"
    );
    assert!(seed_strs.contains("tools/cycle_a.bazelrc"));
    assert!(seed_strs.contains("tools/cycle_b.bazelrc"));
    assert!(!seed_strs.contains("tools/commented_out.bazelrc"));
    assert!(!seed_strs.iter().any(|s| s.contains("escape.bazelrc")));

    // Creating the previously absent try-import file MUST invalidate seed_digest!
    let d_before = compute_seed_digest(&seeds, Some(ws)).unwrap();
    write_rel(ws, "tools/optional_absent.bazelrc", b"build --copt=-O3\n");
    let d_after = compute_seed_digest(&seeds, Some(ws)).unwrap();
    assert_ne!(
        d_before, d_after,
        "creating a previously absent try-import .bazelrc must change seed_digest"
    );
}

#[test]
fn ax_cfg_03_module_bazel_include_comments_and_escapes() {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();

    write_rel(
        ws,
        "MODULE.bazel",
        b"module(name = \"cfg_axiom\")\n\
          # don't let this apostrophe break string scanning\n\
          desc = \"escaped \\\" quote still terminates\" # ignore \"//fake:commented.bzl\"\n\
          include(\"//deps:extra.MODULE.bazel\")\n\
          ext = use_extension(\"//tools:ext.bzl\", \"ext\")\n",
    );
    write_rel(
        ws,
        "deps/extra.MODULE.bazel",
        b"# another don't comment\n\
          include(\"//deps:nested.MODULE.bazel\")\n\
          include(\"//:MODULE.bazel\")\n",
    );
    write_rel(
        ws,
        "deps/nested.MODULE.bazel",
        b"include(\"//deps:extra.MODULE.bazel\")\n",
    );

    let seeds: BTreeSet<String> = discover_default_seeds(ws)
        .into_iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();
    assert!(seeds.contains("MODULE.bazel"));
    assert!(seeds.contains("deps/extra.MODULE.bazel"));
    assert!(
        seeds.contains("deps/nested.MODULE.bazel"),
        "recursive .MODULE.bazel include must be discovered: {seeds:?}"
    );
    assert!(seeds.contains("tools/ext.bzl"));
    assert!(
        !seeds.contains("fake/commented.bzl"),
        "commented-out label must not be discovered"
    );

    let mq_paths = extract_module_bazel_paths(ws);
    assert!(mq_paths.contains("deps/extra.MODULE.bazel"));
    assert!(mq_paths.contains("tools/ext.bzl"));
    assert!(!mq_paths.contains("fake/commented.bzl"));
}

#[test]
fn ax_cfg_04_wrapper_and_lockfile_recorded_inputs_global_seeds() {
    assert!(is_root_global("tools/bazel", &[]));
    assert!(is_root_global(".bazeliskrc", &[]));
    assert!(!is_root_global("nested/tools/bazel", &[]));

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();

    // Without MODULE.bazel (legacy WORKSPACE repo), lockfile_proven is true.
    write_rel(ws, "WORKSPACE.bazel", b"");
    write_rel(ws, "tools/bazel", b"#!/bin/sh\nexec bazel \"$@\"\n");
    write_rel(ws, ".bazeliskrc", b"USE_BAZEL_VERSION=9.3.3\n");
    let legacy_seeds = discover_global_seeds(ws);
    assert!(legacy_seeds.lockfile_proven);
    assert!(legacy_seeds.posix_paths.contains(&"tools/bazel".to_string()));
    assert!(legacy_seeds.posix_paths.contains(&".bazeliskrc".to_string()));

    // Adding MODULE.bazel WITHOUT MODULE.bazel.lock must fail closed (lockfile_proven == false).
    write_rel(ws, "MODULE.bazel", b"module(name = \"m\")\n");
    let missing_lock = discover_global_seeds(ws);
    assert!(
        !missing_lock.lockfile_proven,
        "MODULE.bazel without MODULE.bazel.lock must set lockfile_proven=false"
    );

    // Corrupt MODULE.bazel.lock must also fail closed.
    write_rel(ws, "MODULE.bazel.lock", b"{not json");
    assert!(!discover_global_seeds(ws).lockfile_proven);

    // Valid MODULE.bazel.lock must extract both Bazel 8/9 `recordedInputs` and Bazel 7/8
    // `recordedFileInputs` into global seeds and set lockfile_proven=true.
    write_rel(ws, "crates/sub/Cargo.toml", b"[package]\nname=\"sub\"\n");
    write_rel(ws, "web/package.json", b"{}\n");
    write_rel(
        ws,
        "MODULE.bazel.lock",
        br#"{
            "lockFileVersion": 28,
            "moduleExtensions": {
                "@@rules_rust+//crate_universe:extension.bzl%crate": {
                    "general": {
                        "recordedInputs": [
                            "FILE:@@//crates/sub/Cargo.toml deadbeef",
                            "DIRENTS:@@//crates cafebabe",
                            "FILE:@@other_repo+//ignored.toml 1111"
                        ],
                        "recordedFileInputs": {
                            "@@//web:package.json": "2222"
                        },
                        "generatedRepoSpecs": {}
                    }
                }
            }
        }"#,
    );
    let proven = discover_global_seeds(ws);
    assert!(proven.lockfile_proven);
    assert!(proven.lockfile_recorded_paths.contains("crates/sub/Cargo.toml"));
    assert!(proven.lockfile_recorded_paths.contains("web/package.json"));
    assert!(proven.lockfile_recorded_dirs.contains("crates"));
    assert!(proven.posix_paths.contains(&"crates/sub/Cargo.toml".to_string()));
    assert!(proven.posix_paths.contains(&"web/package.json".to_string()));
    assert!(is_root_global("crates/sub/Cargo.toml", &proven.posix_paths));
    assert!(is_root_global("web/package.json", &proven.posix_paths));
    assert!(!proven.posix_paths.iter().any(|p| p.contains("ignored.toml")));
}

#[test]
fn ax_cfg_05_index_skr1_allowlist_reuse_gate_soundness() {
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let ws_tmp = TempDir::new().unwrap();
        let ws = ws_tmp.path();
        init_git_repo(ws);

        write_rel(ws, "MODULE.bazel", b"module(name = \"reuse_ws\")\n");
        write_rel(
            ws,
            "MODULE.bazel.lock",
            br#"{
                "lockFileVersion": 28,
                "moduleExtensions": {
                    "@@rules_rust+//crate_universe:extension.bzl%crate": {
                        "general": {
                            "recordedInputs": [
                                "FILE:@@//crates/manifest.toml deadbeef"
                            ],
                            "generatedRepoSpecs": {}
                        }
                    }
                }
            }"#,
        );
        write_rel(ws, "p/BUILD.bazel", b"# build\n");
        write_rel(ws, "p/a.rs", b"pub fn a() -> i32 { 1 }\n");
        write_rel(ws, "crates/manifest.toml", b"v = 1\n");
        write_rel(ws, "README.md", b"# doc v1\n");
        write_rel(ws, "tools/bazel", b"#!/bin/sh\nexec bazel \"$@\"\n");
        write_rel(ws, ".bazeliskrc", b"USE_BAZEL_VERSION=9.3.3\n");
        write_rel(ws, "p/ref_a.txt", b"1\n");
        write_rel(ws, "p/ref_b.txt", b"2\n");
        symlink("ref_a.txt", ws.join("p/link.txt")).unwrap();
        git_run(ws, &["add", "."]);
        git_run(ws, &["commit", "-m", "c0"]);
        let c0 = git_run(ws, &["rev-parse", "HEAD"]);

        let tool_dir = TempDir::new().unwrap();
        // Put BOTH `p/a.rs` AND `crates/manifest.toml` AND `p/link.txt` in TGR1 `file_paths`
        // to prove lockfile `recordedInputs` and symlink `TypeChanged` override the allowlist!
        let container = ActionGraphContainer {
            path_fragments: vec![
                PathFragment { id: 1, label: "p/a.rs".into(), parent_id: 0 },
                PathFragment { id: 2, label: "crates/manifest.toml".into(), parent_id: 0 },
                PathFragment { id: 3, label: "p/link.txt".into(), parent_id: 0 },
                PathFragment { id: 4, label: "bazel-out/a.rlib".into(), parent_id: 0 },
            ],
            artifacts: vec![
                AqueryArtifact { id: 10, path_fragment_id: 1, is_tree_artifact: false },
                AqueryArtifact { id: 11, path_fragment_id: 2, is_tree_artifact: false },
                AqueryArtifact { id: 12, path_fragment_id: 3, is_tree_artifact: false },
                AqueryArtifact { id: 13, path_fragment_id: 4, is_tree_artifact: false },
            ],
            dep_set_of_files: vec![DepSetOfFiles {
                id: 20,
                transitive_dep_set_ids: vec![],
                direct_artifact_ids: vec![10, 11, 12],
            }],
            targets: vec![AqueryTarget {
                id: 30,
                label: "//p:lib".into(),
                rule_class_id: 1,
            }],
            actions: vec![AqueryAction {
                target_id: 30,
                mnemonic: "Rustc".into(),
                action_key: "k1".into(),
                input_dep_set_ids: vec![20],
                output_ids: vec![13],
                primary_output_id: 13,
                ..Default::default()
            }],
            ..Default::default()
        };
        let wire = encode_aquery_container(&container);
        let aquery_payload = tool_dir.path().join("aquery.bin");
        fs::write(&aquery_payload, &wire).unwrap();
        let query_target = Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//p:lib".into()),
                rule_class: Some("rust_library".into()),
                location: Some(format!("{}/p/BUILD.bazel:1:1", ws.display())),
                ..Default::default()
            }),
            ..Default::default()
        };
        let mut query_bytes = Vec::new();
        encode_streamed_target(&query_target, &mut query_bytes);
        let query_payload = tool_dir.path().join("query.bin");
        fs::write(&query_payload, &query_bytes).unwrap();
        let fake_bazel = tool_dir.path().join("fake_bazel_dual");
        fs::write(
            &fake_bazel,
            format!(
                "#!/bin/sh\nif [ \"$1\" = \"aquery\" ]; then\n  cat '{}'\nelse\n  cat '{}'\nfi\n",
                aquery_payload.display(),
                query_payload.display(),
            ),
        )
        .unwrap();
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&fake_bazel, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let (forbid_bazel, forbid_marker) =
            write_fail_if_called_bazel(tool_dir.path(), "bazel_forbid");

        let cache_dir = tool_dir.path().join("mq_cache");
        let run_idx = |bazel: &Path, force: bool, extra: &[&str]| {
            let mut cmd = Command::new(bazel_delta_bin());
            cmd.args([
                "index-skr1",
                "--engine",
                "aquery",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--bazelPath",
                bazel.to_str().unwrap(),
                "--cache-dir",
                cache_dir.to_str().unwrap(),
                "--branch",
                "main",
            ]);
            if force {
                cmd.arg("--force-rebuild");
            }
            for a in extra {
                cmd.arg(a);
            }
            cmd.output().expect("run index-skr1")
        };

        // 1. Initial build at C0 (default behavior: no previous baseline -> builds fresh).
        let out0 = run_idx(&fake_bazel, false, &[]);
        assert!(out0.status.success(), "{}", String::from_utf8_lossy(&out0.stderr));
        let idx0_path = PathBuf::from(String::from_utf8_lossy(&out0.stdout).trim());
        let idx0 = ReverseIndex::read_from_path(&idx0_path).unwrap().index;
        assert_eq!(idx0.baseline_sha(), c0);

        // 2. Exact hit at C0 by default -> 0 Bazel calls!
        let exact = run_idx(&forbid_bazel, false, &[]);
        assert!(exact.status.success(), "exact hit failed: {}", String::from_utf8_lossy(&exact.stderr));
        assert!(!forbid_marker.exists(), "Bazel must not be called on exact hit");

        // 3. Leaf source Modified at C1 -> default allowlist skip with 0 Bazel calls, baseline_sha stays C0!
        write_rel(ws, "p/a.rs", b"pub fn a() -> i32 { 2 }\n");
        git_run(ws, &["add", "p/a.rs"]);
        git_run(ws, &["commit", "-m", "c1 leaf"]);
        let c1 = git_run(ws, &["rev-parse", "HEAD"]);

        let skip = run_idx(&forbid_bazel, false, &[]);
        assert!(skip.status.success(), "leaf skip failed: {}", String::from_utf8_lossy(&skip.stderr));
        assert!(!forbid_marker.exists(), "Bazel must not be called on allowlisted leaf edit");
        let kept_path = PathBuf::from(String::from_utf8_lossy(&skip.stdout).trim());
        let kept_idx = ReverseIndex::read_from_path(&kept_path).unwrap().index;
        assert_eq!(
            kept_idx.baseline_sha(),
            c0,
            "default reuse gate MUST NOT mutate baseline_sha from C0 to C1"
        );

        // 3b. `--force-rebuild` bypasses reuse and invokes Bazel!
        let forced = run_idx(&forbid_bazel, true, &[]);
        assert!(
            !forced.status.success() && forbid_marker.exists(),
            "--force-rebuild must bypass reuse and invoke Bazel"
        );
        let _ = fs::remove_file(&forbid_marker);

        // 3c. `--check-reuse-only --head <sha>` succeeds even from a dirty worktree (0 Bazel calls)
        //     and returns non-zero without invoking Bazel when reuse is rejected.
        write_rel(ws, "untracked_dirty.tmp", b"dirty\n");
        let check_ok = run_idx(&forbid_bazel, false, &["--check-reuse-only", "--head", &c1]);
        assert!(
            check_ok.status.success() && !forbid_marker.exists(),
            "--check-reuse-only --head must succeed from dirty worktree without calling Bazel: {}",
            String::from_utf8_lossy(&check_ok.stderr)
        );
        let check_bad_flags = run_idx(
            &forbid_bazel,
            false,
            &["--check-reuse-only", "--head", &c1, "--flags-hash", "other"],
        );
        assert!(
            !check_bad_flags.status.success() && !forbid_marker.exists(),
            "--check-reuse-only must fail without spawning Bazel when flags mismatch"
        );
        let _ = fs::remove_file(ws.join("untracked_dirty.tmp"));

        // Downstream diff --skr1 at C1 -> C1_pr must resolve //p:lib with 0 Bazel calls!
        write_rel(ws, "p/a.rs", b"pub fn a() -> i32 { 3 }\n");
        let diff_out = Command::new(bazel_delta_bin())
            .args([
                "diff",
                "-w",
                ws.to_str().unwrap(),
                "--bazelPath",
                forbid_bazel.to_str().unwrap(),
                "--base",
                &c1,
                "--skr1",
                cache_dir.to_str().unwrap(),
            ])
            .output()
            .expect("diff --skr1");
        assert!(
            diff_out.status.success(),
            "diff --skr1 against reused index failed: {}",
            String::from_utf8_lossy(&diff_out.stderr)
        );
        assert!(!forbid_marker.exists(), "diff --skr1 must not call Bazel");
        assert_eq!(String::from_utf8_lossy(&diff_out.stdout).trim(), "//p:lib");
        git_run(ws, &["checkout", "--", "p/a.rs"]);

        // 4. Every unsafe change class MUST reject default reuse (proven by invoking forbid_bazel -> exit 99).
        let assert_must_rebuild = |label: &str, extra: &[&str]| {
            let _ = fs::remove_file(&forbid_marker);
            let out = run_idx(&forbid_bazel, false, extra);
            assert!(
                !out.status.success() && forbid_marker.exists(),
                "{label}: reuse gate failed open instead of invoking Bazel! stdout={} stderr={}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr),
            );
            let _ = fs::remove_file(&forbid_marker);
        };

        // 4a. Unknown non-Bazel file (README.md not in TGR1.file_paths)
        write_rel(ws, "README.md", b"# doc v2\n");
        git_run(ws, &["add", "README.md"]);
        git_run(ws, &["commit", "-m", "readme"]);
        assert_must_rebuild("unknown README.md outside allowlist", &[]);
        git_run(ws, &["reset", "--hard", &c1]);

        // 4b. Lockfile recordedInput Modified (even though crates/manifest.toml IS in file_paths!)
        write_rel(ws, "crates/manifest.toml", b"v = 2\n");
        git_run(ws, &["add", "crates/manifest.toml"]);
        git_run(ws, &["commit", "-m", "manifest"]);
        assert_must_rebuild("MODULE.bazel.lock recordedInput Modified", &[]);
        git_run(ws, &["reset", "--hard", &c1]);

        // 4c. tools/bazel Modified
        write_rel(ws, "tools/bazel", b"#!/bin/sh\nexec bazel --config=opt \"$@\"\n");
        git_run(ws, &["add", "tools/bazel"]);
        git_run(ws, &["commit", "-m", "tools/bazel"]);
        assert_must_rebuild("tools/bazel Modified", &[]);
        git_run(ws, &["reset", "--hard", &c1]);

        // 4d. .bazeliskrc Modified
        write_rel(ws, ".bazeliskrc", b"USE_BAZEL_VERSION=9.4.0\n");
        git_run(ws, &["add", ".bazeliskrc"]);
        git_run(ws, &["commit", "-m", "bazeliskrc"]);
        assert_must_rebuild(".bazeliskrc Modified", &[]);
        git_run(ws, &["reset", "--hard", &c1]);

        // 4e. Symlink retarget (120000 -> 120000 upgrades to TypeChanged)
        fs::remove_file(ws.join("p/link.txt")).unwrap();
        symlink("ref_b.txt", ws.join("p/link.txt")).unwrap();
        git_run(ws, &["add", "p/link.txt"]);
        git_run(ws, &["commit", "-m", "retarget symlink"]);
        assert_must_rebuild("symlink retarget TypeChanged", &[]);
        git_run(ws, &["reset", "--hard", &c1]);

        // 4f. Added file (glob safety)
        write_rel(ws, "p/new.rs", b"pub fn b() {}\n");
        git_run(ws, &["add", "p/new.rs"]);
        git_run(ws, &["commit", "-m", "added file"]);
        assert_must_rebuild("Added file", &[]);
        git_run(ws, &["reset", "--hard", &c1]);

        // 4g. Mismatched --bazel-arg flags hash
        assert_must_rebuild("mismatched --bazel-arg", &["--bazel-arg=-c", "--bazel-arg=opt"]);

        // 4h. Missing Git-tracked MODULE.bazel.lock (even if an untracked .gitignored copy exists on disk!)
        git_run(ws, &["rm", "MODULE.bazel.lock"]);
        write_rel(ws, ".gitignore", b"MODULE.bazel.lock\n");
        git_run(ws, &["add", ".gitignore"]);
        git_run(ws, &["commit", "-m", "untrack lockfile"]);
        // Rebuild baseline while lockfile is untracked, then make a leaf edit and place a
        // .gitignored MODULE.bazel.lock on disk -> MUST still fail closed (lockfile_proven=false)!
        let out_nolock = run_idx(&fake_bazel, true, &[]);
        assert!(out_nolock.status.success());
        write_rel(ws, "MODULE.bazel.lock", b"{\"lockFileVersion\": 28}\n");
        write_rel(ws, "p/a.rs", b"pub fn a() -> i32 { 99 }\n");
        git_run(ws, &["add", "p/a.rs"]);
        git_run(ws, &["commit", "-m", "leaf without tracked lockfile"]);
        assert_must_rebuild("untracked .gitignored MODULE.bazel.lock", &[]);

        // 5. Pure API check: check_allowlist_reuse rejects unauthenticated HEAD and missing overlay.
        assert!(matches!(
            kept_idx.check_allowlist_reuse(&Tgr1ReuseRequest {
                current_oid: "HEAD",
                expected_flags_hash: kept_idx.flags_hash(),
                require_workspace_complete: true,
                require_query_meta: false,
                lockfile_proven: true,
                drift: DriftInput::Available(&[]),
                extra_full_globs: &[],
            }),
            Tgr1ReuseDecision::Rebuild(_)
        ));
    }
}

// ===========================================================================
// Mechanical 1-to-1 Completeness Lock (`spec/AXIOMS.md` <-> this file)
// ===========================================================================

#[test]
fn axiom_registry_completeness_lock() {
    let axioms_md = fs::read_to_string("spec/AXIOMS.md")
        .expect("read spec/AXIOMS.md (must be in cwd or Bazel data)");
    let tests_rs = fs::read_to_string("tests/axiom_boundary_contracts.rs")
        .expect("read tests/axiom_boundary_contracts.rs (must be in cwd or Bazel data)");

    // 1. Extract `(AX-..., expected_fn_name)` from markdown table rows in `spec/AXIOMS.md`.
    let mut registry: BTreeMap<String, String> = BTreeMap::new();
    for (line_no, line) in axioms_md.lines().enumerate() {
        let trimmed = line.trim();
        if !trimmed.starts_with("| `AX-") {
            continue;
        }
        let cols: Vec<&str> = trimmed.split('|').map(str::trim).collect();
        // Format: | `AX-...` | Guarantee | Formal Spec | Production | `ax_...` |
        assert!(
            cols.len() >= 6,
            "spec/AXIOMS.md:{} malformed axiom table row: {line}",
            line_no + 1
        );
        let id = cols[1].trim_matches('`').to_string();
        let guarantee = cols[2];
        let formal_spec = cols[3];
        let prod_code = cols[4];
        let fn_name = cols[5].trim_matches('`').to_string();

        assert!(!guarantee.is_empty(), "empty guarantee for {id}");
        assert!(!formal_spec.is_empty(), "empty formal spec mapping for {id}");
        assert!(!prod_code.is_empty(), "empty production mapping for {id}");

        let expected_prefix = format!("{}_", id.to_ascii_lowercase().replace('-', "_"));
        assert!(
            fn_name.starts_with(&expected_prefix),
            "spec/AXIOMS.md:{}: test `{fn_name}` must start with `{expected_prefix}` for `{id}`",
            line_no + 1
        );
        assert!(
            registry.insert(id.clone(), fn_name).is_none(),
            "duplicate Axiom ID `{id}` in spec/AXIOMS.md"
        );
    }

    assert!(
        !registry.is_empty(),
        "spec/AXIOMS.md must declare at least one AX-* axiom"
    );

    // 2. Extract every `fn ax_*(` test function in `tests/axiom_boundary_contracts.rs`.
    let mut implemented_fns: BTreeSet<String> = BTreeSet::new();
    for line in tests_rs.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("fn ax_")
            && let Some((suffix, _)) = rest.split_once('(')
        {
            let full = format!("ax_{suffix}");
            assert!(
                implemented_fns.insert(full.clone()),
                "duplicate contract test function `{full}`"
            );
        }
    }

    // 3. Assert 100% 1-to-1 bijection between `spec/AXIOMS.md` and `tests/axiom_boundary_contracts.rs`.
    let registered_fns: BTreeSet<String> = registry.values().cloned().collect();
    let missing_tests: Vec<(&String, &String)> = registry
        .iter()
        .filter(|(_, f)| !implemented_fns.contains(f.as_str()))
        .collect();
    let unregistered_tests: Vec<&String> = implemented_fns
        .iter()
        .filter(|f| !registered_fns.contains(f.as_str()))
        .collect();

    assert!(
        missing_tests.is_empty(),
        "Axioms in spec/AXIOMS.md missing contract tests: {missing_tests:?}"
    );
    assert!(
        unregistered_tests.is_empty(),
        "Contract tests in tests/axiom_boundary_contracts.rs missing from spec/AXIOMS.md: {unregistered_tests:?}"
    );
    assert_eq!(registry.len(), implemented_fns.len());
}
