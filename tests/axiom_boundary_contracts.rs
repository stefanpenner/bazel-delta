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
    parse_git_status_strict,
};
use bazel_delta::tgr1::{Tgr1EvalRequest, Tgr1Index};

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
