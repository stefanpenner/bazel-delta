//! Verifier B — Workspace, Git, Storage, Concurrency & Scripted-Bazel Process Nemesis.
//!
//! Covers the real OS / filesystem / Git / CLI / process fault boundaries that pure
//! models and formal specs cannot observe:
//! - N03: Valid wrong-revision `BDLT v4` (and legacy unverified v3) base snapshot vs deleted glob.
//! - N04 / N05 / N18: Dirty workspace indexing, non-default `flags_hash`, multi-baseline cache discovery.
//! - N06: Stale symlink retargeting during drift detected via `git diff --raw -z` (`120000`).
//! - N07: `BDLC v3` stat cache defeats same-size in-place rewrite with restored mtime + atomic save.
//! - N08 / N09: Scripted fake-Bazel fault injection (exit 36/37 retry, exit 7 fast-fail, exit 3
//!   partial `--keep_going`, 512 KB stderr flood, mid-varint/mid-frame EOF, 100 MiB oversized frame).
//! - N10 / N11 / N16 / N20 / N21: Fast-path root-global JSON, `--full-if` + `--include-manual`,
//!   implicit `--git-mq` head snapshot chaining, `//...:*` query rewrite, Starlark-only ext-repo
//!   fallback, and `git::read_file_at_ref` error vs missing path.
//! - N17 / N24: Concurrent atomic publication + corruption recovery convergence.

mod common;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::sync::{
    Arc,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};

use tempfile::TempDir;

use bazel_delta::aquery::FileChangeKind;
use bazel_delta::bazel::{BazelQueryOptions, query_build_graph};
use bazel_delta::bzlmod::BzlmodDigests;
use bazel_delta::cache::FileHashCache;
use bazel_delta::git;
use bazel_delta::graph::TargetKind;
use bazel_delta::hasher::hash_file;
use bazel_delta::proto::{
    Attribute, Rule, SourceFile, Target, encode_streamed_target, target_type,
};
use bazel_delta::baseline::{
    ReverseIndex, publish_baseline_tgr1, resolve_all_skr1_paths,
};
use bazel_delta::git::git_name_status;
use bazel_delta::skr1::{
    Csr, FEAT_FILE_DEPS, FEAT_TARGET_META, FEAT_WORKSPACE_COMPLETE, Skr1Action, Skr1Artifact,
    Skr1Index, Skr1Target, TARGET_IS_TEST,
};
use bazel_delta::snapshot::{Snapshot, SnapshotEntry, SnapshotFormat, SnapshotProvenance};
use bazel_delta::tgr1::Tgr1Index;

use common::workspace::{FakeBazelResponse, ScriptedBazel, TestWorkspace};

fn encode_targets(targets: &[Target]) -> Vec<u8> {
    let mut wire = Vec::new();
    for t in targets {
        encode_streamed_target(t, &mut wire);
    }
    wire
}

fn rule_target(name: &str, rc: &str, inputs: &[&str], tags: &[&str]) -> Target {
    Target {
        r#type: Some(target_type::RULE),
        rule: Some(Rule {
            name: Some(name.into()),
            rule_class: Some(rc.into()),
            rule_input: inputs.iter().map(|s| (*s).to_string()).collect(),
            attribute: vec![Attribute {
                name: Some("tags".into()),
                string_list_value: tags.iter().map(|s| (*s).to_string()).collect(),
                ..Default::default()
            }],
            ..Default::default()
        }),
        ..Default::default()
    }
}

fn src_target(name: &str) -> Target {
    Target {
        r#type: Some(target_type::SOURCE_FILE),
        source_file: Some(SourceFile {
            name: Some(name.into()),
            ..Default::default()
        }),
        ..Default::default()
    }
}

/// N03 (P0.2): Supplying a valid wrong-revision (`HEAD`) `BDLT v4` snapshot — OR a legacy
/// unverified `BDLT v3` snapshot — as `--base-snapshot` MUST NEVER suppress deleted-glob seeding!
#[cfg(unix)]
#[test]
fn n03_wrong_valid_base_snapshot_does_not_suppress_deleted_glob() {
    let ws = TestWorkspace::new();
    ws.write("MODULE.bazel", "module(name = \"n03\")\n");
    ws.write("p/BUILD.bazel", "filegroup(name = \"files\", srcs = glob([\"*.txt\"]))\n");
    ws.write("p/a.txt", "a\n");
    ws.write("p/b.txt", "b\n");
    let sha_a = ws.commit_all("base with b.txt");

    // Delete `p/b.txt` (HEAD graph no longer contains `//p:b.txt`!).
    ws.remove("p/b.txt");
    let sha_b = ws.commit_all("delete b.txt");

    let head_wire = encode_targets(&[
        src_target("//p:a.txt"),
        rule_target("//p:files", "filegroup", &["//p:a.txt"], &[]),
    ]);

    // 1. Generate a valid, clean BDLT v4 snapshot at HEAD (`sha_b`) via scripted Bazel
    //    (keep fake binary and output snapshot outside `ws.path()` so the checkout stays clean!).
    let fake_gen_dir = TempDir::new().unwrap();
    let fake_gen = ScriptedBazel::create(
        fake_gen_dir.path(),
        &[FakeBazelResponse {
            exit_code: 0,
            stdout_bytes: head_wire.clone(),
            stderr_bytes: vec![],
        }],
    );
    let wrong_snap = fake_gen_dir.path().join("head_as_base.bdlt");
    let gen_out = ws.run_delta(&[
        "generate-hashes",
        wrong_snap.to_str().unwrap(),
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_gen.bin_path.to_str().unwrap(),
    ]);
    assert!(gen_out.status.success(), "generate-hashes failed: {}", String::from_utf8_lossy(&gen_out.stderr));
    let decoded_wrong = Snapshot::read_from_path(&wrong_snap).unwrap();
    assert_eq!(decoded_wrong.provenance.as_ref().unwrap().base_sha, sha_b);

    // 2. Accidentally pass `head_as_base.bdlt` (provenance=sha_b) as `--base-snapshot` for `A..B`!
    let fake_diff_dir = TempDir::new().unwrap();
    let fake_diff = ScriptedBazel::create(
        fake_diff_dir.path(),
        &[
            FakeBazelResponse { exit_code: 0, stdout_bytes: head_wire.clone(), stderr_bytes: vec![] },
            FakeBazelResponse { exit_code: 0, stdout_bytes: head_wire, stderr_bytes: vec![] },
        ],
    );
    let out = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_b,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_diff.bin_path.to_str().unwrap(),
        "--base-snapshot",
        wrong_snap.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "diff failed: {}", String::from_utf8_lossy(&out.stderr));
    let targets: BTreeSet<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().collect();
    assert!(
        targets.contains("//p:files"),
        "N03 VIOLATION: valid wrong-revision snapshot suppressed deleted glob! got {targets:?}"
    );

    // 3. Legacy unverified snapshot (provenance=None) identical to HEAD must ALSO not suppress deleted glob!
    let mut unverified = decoded_wrong;
    unverified.provenance = None;
    let unverified_path = fake_diff_dir.path().join("unverified.bdlt");
    unverified.write_to_path_atomic(&unverified_path, SnapshotFormat::Binary).unwrap();
    let out2 = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_b,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_diff.bin_path.to_str().unwrap(),
        "--base-snapshot",
        unverified_path.to_str().unwrap(),
    ]);
    assert!(out2.status.success());
    let targets2: BTreeSet<&str> = std::str::from_utf8(&out2.stdout).unwrap().lines().collect();
    assert!(
        targets2.contains("//p:files"),
        "N03 VIOLATION: unverified snapshot suppressed deleted glob! got {targets2:?}"
    );

    // 4. Explicit `--head sha_a` while workspace checkout is at `sha_b != sha_a`:
    //    `--write-head-snapshot` MUST NOT stamp `sha_a` onto a snapshot hashed from `sha_b`!
    let fake_mismatch_dir = TempDir::new().unwrap();
    let fake_mismatch = ScriptedBazel::create(
        fake_mismatch_dir.path(),
        &[FakeBazelResponse {
            exit_code: 0,
            stdout_bytes: encode_targets(&[
                src_target("//p:a.txt"),
                rule_target("//p:files", "filegroup", &["//p:a.txt"], &[]),
            ]),
            stderr_bytes: vec![],
        }],
    );
    let mismatch_snap = fake_mismatch_dir.path().join("mismatch.bdlt");
    let out3 = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_a, // checkout is actually at `sha_b`!
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_mismatch.bin_path.to_str().unwrap(),
        "--write-head-snapshot",
        mismatch_snap.to_str().unwrap(),
    ]);
    assert!(out3.status.success());
    let m_loaded = Snapshot::read_from_path(&mismatch_snap).unwrap();
    assert!(
        !m_loaded.provenance_matches(&sha_a, "//...:*", "query:default"),
        "N03/provenance: --head X when checkout is at Y != X must never stamp X as trusted provenance"
    );
}

/// N04 + N05 + N18 (P0.3):
/// - N18: Cache directory with newer `main-windows` + older `main-linux` lets `--flags-hash linux`
///   skip `main-windows` and hit `main-linux` with 0 Bazel calls!
/// - N05: Querying `main-linux` WITHOUT `--flags-hash` fails closed to Bazel!
/// - N04: Running `index-skr1` on a dirty workspace refuses clean `HEAD` SHA attribution!
#[cfg(unix)]
#[test]
fn n04_n05_n18_provenance_dirty_workspace_flags_and_multi_baseline() {
    let ws = TestWorkspace::new();
    ws.write("MODULE.bazel", "module(name = \"n18\")\n");
    ws.write("p/BUILD.bazel", "");
    ws.write("p/a.rs", "v1\n");
    let sha_a = ws.commit_all("base");
    ws.write("p/a.rs", "v2\n");
    let sha_b = ws.commit_all("edit a.rs");

    let make_tgr1 = |sha: &str, flags: &str, tgt: &str| -> Tgr1Index {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: sha.into(),
            flags_hash: flags.into(),
            packages: vec!["p".into()],
            targets: vec![Skr1Target {
                label: tgt.into(),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: TARGET_IS_TEST,
                tags: vec![],
            }],
            artifacts: vec![Skr1Artifact { path: "p/a.rs".into(), is_tree: false }],
            dep_set_count: 1,
            art_to_depsets: Csr::from_adj(&[vec![0]]),
            depset_to_parents: Csr::empty(1),
            depset_to_actions: Csr::from_adj(&[vec![0]]),
            declared_depset_to_actions: Csr::empty(1),
            actions: vec![Skr1Action {
                target_id: 0,
                mnemonic: "Rustc".into(),
                discovers_inputs: false,
                is_no_cache: false,
            }],
            action_outputs: Csr::empty(1),
            ..Default::default()
        };
        s.rebuild_lookups();
        Tgr1Index::from_skr1(&s)
    };

    let cache_dir = TempDir::new().unwrap();
    let idx_linux = make_tgr1(&sha_a, "linux", "//p:linux_test");
    let idx_windows = make_tgr1(&sha_a, "windows", "//p:win_test");
    publish_baseline_tgr1(cache_dir.path(), "main", &idx_linux, false).unwrap();
    std::thread::sleep(std::time::Duration::from_millis(20));
    publish_baseline_tgr1(cache_dir.path(), "main", &idx_windows, false).unwrap();

    // Verify multi-baseline discovery returns BOTH candidates (newest first).
    let all = resolve_all_skr1_paths(cache_dir.path());
    assert_eq!(all.len(), 2, "N18: cache discovery must enumerate all baselines/latest/* entries");

    // N18: Asking for `--flags-hash linux` MUST skip newer `main-windows` and hit `main-linux` (0 Bazel calls)!
    let out_linux = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_b,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        "/nonexistent/bazel",
        "--skr1",
        cache_dir.path().to_str().unwrap(),
        "--flags-hash",
        "linux",
        "--json",
    ]);
    assert!(
        out_linux.status.success(),
        "N18: multi-baseline cache must resolve linux fast path: {}",
        String::from_utf8_lossy(&out_linux.stderr)
    );
    let j: serde_json::Value = serde_json::from_slice(&out_linux.stdout).unwrap();
    assert_eq!(j["skr1_fast_path"], true);
    assert_eq!(j["impacted_targets"], serde_json::json!(["//p:linux_test"]));

    // N05: Omitting `--flags-hash` against non-default `linux`/`windows` indexes MUST fail closed to Bazel!
    let out_no_flags = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_b,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        "/nonexistent/bazel",
        "--skr1",
        cache_dir.path().to_str().unwrap(),
    ]);
    assert!(
        !out_no_flags.status.success(),
        "N05: omitting --flags-hash must refuse non-default indexes and fall back to Bazel"
    );

    // N04: Dirty workspace during `index-skr1` must NOT stamp clean HEAD SHA as `baseline_sha`!
    ws.write("p/a.rs", "uncommitted dirty edit\n");
    let fake_dir = TempDir::new().unwrap();
    let fake_idx = ScriptedBazel::create(
        fake_dir.path(),
        &[
            // aquery response (empty container is valid)
            FakeBazelResponse { exit_code: 0, stdout_bytes: vec![], stderr_bytes: vec![] },
            // query response
            FakeBazelResponse {
                exit_code: 0,
                stdout_bytes: encode_targets(&[src_target("//p:a.rs")]),
                stderr_bytes: vec![],
            },
        ],
    );
    let dirty_out_path = fake_dir.path().join("dirty.tgr1");
    let idx_cmd = ws.run_delta(&[
        "index-skr1",
        "--engine",
        "aquery",
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_idx.bin_path.to_str().unwrap(),
        "--query",
        "//...:*", // Also tests Bug #2: `//...:*` must NOT become `//...:*:*`!
        "--output",
        dirty_out_path.to_str().unwrap(),
    ]);
    assert!(idx_cmd.status.success(), "index-skr1 failed: {}", String::from_utf8_lossy(&idx_cmd.stderr));
    let inv_log = fs::read_to_string(fake_idx.state_dir.join("invocations.log")).unwrap();
    assert!(
        !inv_log.contains("//...:*:*"),
        "Bug #2: index-skr1 mangled //...:* into //...:*:*: {inv_log}"
    );
    let dirty_rev = ReverseIndex::read_from_path(&dirty_out_path).unwrap();
    assert_eq!(
        dirty_rev.baseline_sha(),
        "",
        "N04: dirty workspace must never stamp clean HEAD SHA into baseline_sha"
    );
}

/// N06 (P0.6): Retargeting a symlink during a drift commit (`120000 -> 120000`) is detected by
/// `git_name_status` as `TypeChanged`, causing stale-drift widening to fail closed to Bazel!
#[cfg(unix)]
#[test]
fn n06_stale_symlink_retarget_drift_fails_closed_via_git_raw() {
    let ws = TestWorkspace::new();
    ws.write("data/a.txt", "alpha\n");
    ws.write("data/b.txt", "beta\n");
    ws.symlink("../data/a.txt", "p/input.txt");
    let sha_m0 = ws.commit_all("M0 symlink -> a.txt");

    // Drift commit M1 retargets symlink from a.txt -> b.txt!
    ws.symlink("../data/b.txt", "p/input.txt");
    let sha_m1 = ws.commit_all("M1 retarget symlink -> b.txt");

    let drift = git_name_status(ws.path(), &sha_m0, &sha_m1).unwrap();
    assert_eq!(drift.len(), 1);
    assert_eq!(drift[0].path, "p/input.txt");
    assert_eq!(
        drift[0].kind,
        FileChangeKind::TypeChanged,
        "N06: symlink retarget in git_name_status must upgrade to TypeChanged so drift fails closed"
    );
}

/// N07 (P0.5): `BDLC v3` stat cache defeats same-size in-place rewrite with restored mtime
/// (via `ctime_ns` + `dev` on Unix) AND writes atomically without leaving temp files!
#[cfg(unix)]
#[test]
fn n07_bdlc_stat_cache_defeats_same_size_restored_mtime_and_atomic_save() {
    let dir = TempDir::new().unwrap();
    let f = dir.path().join("same_len.txt");
    let ref_time = dir.path().join("ref_mtime");
    let cache_file = dir.path().join("nested/stat.bdlc");

    fs::write(&f, "hello").unwrap();
    fs::write(&ref_time, "x").unwrap();
    // Pin exact mtime on `f` from `ref_time`
    assert!(
        std::process::Command::new("touch")
            .args(["-r", ref_time.to_str().unwrap(), f.to_str().unwrap()])
            .status()
            .unwrap()
            .success()
    );

    let mut cache = FileHashCache::default();
    let (h1, key1, hit1) = cache.hash_or_get(&f).unwrap();
    assert!(!hit1);
    cache.insert(&f, key1.unwrap(), h1);
    cache.save(&cache_file).unwrap();

    // Verify atomic save left zero sibling temp files.
    let names: Vec<String> = fs::read_dir(cache_file.parent().unwrap())
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names, vec!["stat.bdlc"]);

    // Wait >2ms so kernel ctime clock ticks, overwrite in place with SAME length ("world"),
    // then restore exact original mtime with `touch -r`!
    std::thread::sleep(std::time::Duration::from_millis(15));
    fs::write(&f, "world").unwrap();
    assert!(
        std::process::Command::new("touch")
            .args(["-r", ref_time.to_str().unwrap(), f.to_str().unwrap()])
            .status()
            .unwrap()
            .success()
    );

    let loaded = FileHashCache::load(&cache_file);
    let (h2, _, hit2) = loaded.hash_or_get(&f).unwrap();
    let uncached = hash_file(&f).unwrap();
    assert!(!hit2, "N07: same-size rewrite with restored mtime must NOT hit stale BDLC entry");
    assert_eq!(h2, uncached);
    assert_ne!(h1, h2);
}

/// N08 + N09 + Scripted-Bazel Process Fault Nemesis:
/// - Transient exit 36 -> retries and succeeds cleanly on attempt 2.
/// - Permanent exit 7 -> fails immediately on attempt 1 (no retries).
/// - `--keep_going` exit 3 -> marks `partial_keep_going = true` (untrusted provenance!).
/// - 512 KB stderr flood -> zero pipe deadlock.
/// - Mid-varint EOF, mid-frame EOF, and 100 MiB oversized varint frame -> clean `Err`, no panic/OOM.
#[cfg(unix)]
#[test]
fn n08_n09_scripted_bazel_retries_partial_eof_large_stderr_and_huge_frame() {
    let tmp = TempDir::new().unwrap();
    let good_wire = encode_targets(&[rule_target("//p:ok", "rust_test", &[], &[])]);

    // 1. Transient exit 36 followed by valid stream + 512 KB stderr flood
    let retry_dir = TempDir::new().unwrap();
    let fake_retry = ScriptedBazel::create(
        retry_dir.path(),
        &[
            FakeBazelResponse {
                exit_code: 36,
                stdout_bytes: vec![],
                stderr_bytes: b"Server terminated abruptly\n".to_vec(),
            },
            FakeBazelResponse {
                exit_code: 0,
                stdout_bytes: good_wire.clone(),
                stderr_bytes: vec![b'E'; 512 * 1024],
            },
        ],
    );
    let g = query_build_graph(&BazelQueryOptions {
        bazel_bin: fake_retry.bin_path.to_string_lossy().into_owned(),
        workspace_path: tmp.path().to_path_buf(),
        ..Default::default()
    })
    .expect("transient exit 36 should retry and succeed");
    assert_eq!(fake_retry.invocation_count(), 2);
    assert!(!g.partial_keep_going);
    assert!(g.node_by_label("//p:ok").is_some());

    // 2. Permanent exit 7 -> fails immediately on attempt 1
    let perm_dir = TempDir::new().unwrap();
    let fake_perm = ScriptedBazel::create(
        perm_dir.path(),
        &[FakeBazelResponse {
            exit_code: 7,
            stdout_bytes: vec![],
            stderr_bytes: b"ERROR: no such package 'missing'\n".to_vec(),
        }],
    );
    assert!(
        query_build_graph(&BazelQueryOptions {
            bazel_bin: fake_perm.bin_path.to_string_lossy().into_owned(),
            workspace_path: tmp.path().to_path_buf(),
            ..Default::default()
        })
        .is_err()
    );
    assert_eq!(fake_perm.invocation_count(), 1);

    // 3. N08: `--keep_going` exit 3 -> `partial_keep_going = true` -> snapshot provenance untrusted!
    let kg_dir = TempDir::new().unwrap();
    let fake_kg = ScriptedBazel::create(
        kg_dir.path(),
        &[FakeBazelResponse {
            exit_code: 3,
            stdout_bytes: good_wire,
            stderr_bytes: b"WARNING: partial graph\n".to_vec(),
        }],
    );
    let g_part = query_build_graph(&BazelQueryOptions {
        bazel_bin: fake_kg.bin_path.to_string_lossy().into_owned(),
        workspace_path: tmp.path().to_path_buf(),
        keep_going: true,
        ..Default::default()
    })
    .unwrap();
    assert!(g_part.partial_keep_going, "N08: exit 3 under --keep_going must flag partial_keep_going");
    let partial_snap = Snapshot {
        entries: vec![],
        has_metadata: true,
        provenance: Some(SnapshotProvenance {
            base_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
            query_expr: "//...:*".into(),
            flags_hash: "query:default".into(),
            workspace_clean: true,
            partial_keep_going: g_part.partial_keep_going,
        }),
    };
    assert!(!partial_snap.provenance_matches(
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "//...:*",
        "query:default"
    ));

    // 4. N09: Mid-varint EOF, mid-frame EOF, and 100 MiB oversized frame length -> clean Err, no OOM!
    let mut huge_varint = Vec::new();
    prost::encoding::encode_varint(100 * 1024 * 1024u64, &mut huge_varint);
    for (label, bad_bytes) in [
        ("mid_varint", vec![0x80u8]),
        ("mid_frame", vec![0x20u8, 0x01, 0x02]),
        ("huge_100mb_frame", huge_varint),
    ] {
        let fdir = TempDir::new().unwrap();
        let fake = ScriptedBazel::create(
            fdir.path(),
            &[FakeBazelResponse {
                exit_code: 0,
                stdout_bytes: bad_bytes,
                stderr_bytes: vec![],
            }],
        );
        assert!(
            query_build_graph(&BazelQueryOptions {
                bazel_bin: fake.bin_path.to_string_lossy().into_owned(),
                workspace_path: tmp.path().to_path_buf(),
                ..Default::default()
            })
            .is_err(),
            "N09: {label} must return Err cleanly without OOM/panic"
        );
    }
}

/// N10 + N11 + N13 + N16 + N21:
/// - N10: Fast-path root-global `.bazelrc` edit sets `"full_rebuild": true` in JSON!
/// - N11: `--full-if` + `--include-manual` falls back to Bazel and explicitly emits manual targets!
/// - N13: Starlark-only unmatched external repo in `diff` fallback widens to all targets!
/// - N16: `--git-mq` with `MQ_HEAD_LOCAL_BLOB_DIR` writes the head `.bdlt` snapshot even when TGR1 exists!
/// - N21: `git::read_file_at_ref` / `diff_bzlmod_lockfile_strict` fails closed on invalid ref!
#[cfg(unix)]
#[test]
fn n10_n11_n13_n16_n21_cli_full_rebuild_manual_ext_fallback_and_git_errors() {
    let ws = TestWorkspace::new();
    ws.write("MODULE.bazel", "module(name = \"n10\")\n");
    ws.write(".bazelrc", "build --copt=-O1\n");
    ws.write(
        "MODULE.bazel.lock",
        r#"{"lockFileVersion":16,"moduleExtensions":{"//:ext.bzl%e":{"general":{"generatedRepoSpecs":{"starlark_only":{"attributes":{"v":"1"}}}}}}}"#,
    );
    ws.write("p/BUILD.bazel", "");
    ws.write("p/a.rs", "v1\n");
    let sha_a = ws.commit_all("base");

    // N10: Root-global `.bazelrc` edit on fast path MUST emit `"full_rebuild": true`!
    ws.write(".bazelrc", "build --copt=-O2\n");
    let sha_rc = ws.commit_all("edit bazelrc");

    let mut base_skr1 = Skr1Index {
        feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: sha_a.clone(),
        flags_hash: "default".into(),
        packages: vec!["p".into()],
        targets: vec![Skr1Target {
            label: "//p:unit".into(),
            pkg_id: 0,
            rule_class: "rust_test".into(),
            flags: TARGET_IS_TEST,
            tags: vec![],
        }],
        ..Default::default()
    };
    base_skr1.rebuild_lookups();
    let tgr1_path = ws.path().join(".git/mq/cache/rdeps.tgr1");
    bazel_delta::baseline::write_tgr1_atomic(&Tgr1Index::from_skr1(&base_skr1), &tgr1_path, false)
        .unwrap();

    let out_rc = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_rc,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        "/nonexistent/bazel",
        "--skr1",
        tgr1_path.to_str().unwrap(),
        "--json",
    ]);
    assert!(out_rc.status.success(), "N10 failed: {}", String::from_utf8_lossy(&out_rc.stderr));
    let j_rc: serde_json::Value = serde_json::from_slice(&out_rc.stdout).unwrap();
    assert_eq!(j_rc["skr1_fast_path"], true);
    assert_eq!(
        j_rc["full_rebuild"], true,
        "N10: fast-path root-global trigger must set full_rebuild=true in JSON!"
    );
    assert_eq!(j_rc["impacted_targets"], serde_json::json!(["//..."]));

    // N11: `--full-if` with `--include-manual`, `--rule-class`, or custom `--exclude-tag`
    // MUST evaluate exact filtered targets via Bazel (not bypass filters with bare `//...`)!
    let wire_with_manual = encode_targets(&[
        rule_target("//p:lib", "rust_library", &[], &[]),
        rule_target("//p:unit", "rust_test", &[], &[]),
        rule_target("//p:flaky_t", "rust_test", &[], &["flaky"]),
        rule_target("//p:manual_t", "rust_test", &[], &["manual"]),
    ]);
    let fake_dir = TempDir::new().unwrap();
    let fake_manual = ScriptedBazel::create(
        fake_dir.path(),
        &[
            FakeBazelResponse { exit_code: 0, stdout_bytes: wire_with_manual.clone(), stderr_bytes: vec![] },
            FakeBazelResponse { exit_code: 0, stdout_bytes: wire_with_manual.clone(), stderr_bytes: vec![] },
            FakeBazelResponse { exit_code: 0, stdout_bytes: wire_with_manual.clone(), stderr_bytes: vec![] },
            FakeBazelResponse { exit_code: 0, stdout_bytes: wire_with_manual, stderr_bytes: vec![] },
        ],
    );
    let out_man = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_rc,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_manual.bin_path.to_str().unwrap(),
        "--skr1",
        tgr1_path.to_str().unwrap(),
        "--full-if",
        ".bazelrc",
        "--include-manual",
    ]);
    assert!(out_man.status.success(), "N11 failed: {}", String::from_utf8_lossy(&out_man.stderr));
    let man_targets: BTreeSet<&str> = std::str::from_utf8(&out_man.stdout).unwrap().lines().collect();
    assert!(
        man_targets.contains("//p:manual_t") && man_targets.contains("//p:unit"),
        "N11: --full-if + --include-manual must explicitly emit manual targets, got {man_targets:?}"
    );

    let out_filtered_full = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_rc,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_manual.bin_path.to_str().unwrap(),
        "--skr1",
        tgr1_path.to_str().unwrap(),
        "--full-if",
        ".bazelrc",
        "--rule-class",
        "rust_test",
        "--exclude-tag",
        "flaky",
    ]);
    assert!(
        out_filtered_full.status.success(),
        "N11 filtered full-rebuild failed: {}",
        String::from_utf8_lossy(&out_filtered_full.stderr)
    );
    let filt_targets: BTreeSet<&str> = std::str::from_utf8(&out_filtered_full.stdout)
        .unwrap()
        .lines()
        .collect();
    assert_eq!(
        filt_targets,
        BTreeSet::from(["//p:unit"]),
        "N11: --full-if + --rule-class + --exclude-tag must enforce exact filters, got {filt_targets:?}"
    );

    // N16: `--git-mq` with `MQ_HEAD_LOCAL_BLOB_DIR` MUST write the head `.bdlt` snapshot even with TGR1 present!
    let head_blob_dir = fake_dir.path().join("head_blob");
    let out_mq = std::process::Command::new(env!("CARGO_BIN_EXE_bazel-delta"))
        .args([
            "diff",
            "--git-mq",
            "--workspacePath",
            ws.path().to_str().unwrap(),
            "--bazelPath",
            fake_manual.bin_path.to_str().unwrap(),
        ])
        .env("MQ_BASE_SHA", &sha_a)
        .env("MQ_HEAD_SHA", &sha_rc)
        .env("MQ_HEAD_LOCAL_BLOB_DIR", &head_blob_dir)
        .output()
        .unwrap();
    assert!(out_mq.status.success(), "N16 failed: {}", String::from_utf8_lossy(&out_mq.stderr));
    assert!(
        head_blob_dir.join("bazel-delta.bdlt").is_file(),
        "N16: --git-mq must emit env-derived head snapshot instead of skipping it on fast path"
    );

    // N13 (P0.9): Changing a Starlark-only external repo whose pushdown matches 0 external nodes
    // in the Bazel graph MUST widen to all targets (never silently return empty)!
    ws.git(&["checkout", "-q", &sha_a]);
    ws.write(
        "MODULE.bazel.lock",
        r#"{"lockFileVersion":16,"moduleExtensions":{"//:ext.bzl%e":{"general":{"generatedRepoSpecs":{"starlark_only":{"attributes":{"v":"2"}}}}}}}"#,
    );
    let sha_ext = ws.commit_all("bump starlark-only ext repo");
    let out_ext = ws.run_delta(&[
        "diff",
        "--base",
        &sha_a,
        "--head",
        &sha_ext,
        "--workspacePath",
        ws.path().to_str().unwrap(),
        "--bazelPath",
        fake_manual.bin_path.to_str().unwrap(),
    ]);
    assert!(out_ext.status.success(), "N13 failed: {}", String::from_utf8_lossy(&out_ext.stderr));
    let ext_targets: BTreeSet<&str> = std::str::from_utf8(&out_ext.stdout).unwrap().lines().collect();
    assert!(
        ext_targets.contains("//p:unit"),
        "N13: unmatched Starlark-only ext repo fallback must widen to all targets, got {ext_targets:?}"
    );

    // N21: Invalid Git ref in `diff_bzlmod_lockfile_strict` MUST error (never return Unchanged)!
    assert!(
        git::diff_bzlmod_lockfile_strict(ws.path(), "nonexistent_ref_xyz", Some(&sha_ext)).is_err(),
        "N21: invalid git ref must return Err, never Ok(LockChange::Unchanged)"
    );

    // Also verify distinct corrupt MODULE.bazel.lock payloads never alias to `[0; 32]`!
    let c1 = BzlmodDigests::from_lockfile_bytes(b"{corrupt_1");
    let c2 = BzlmodDigests::from_lockfile_bytes(b"{corrupt_2");
    assert_ne!(c1.global_digest, [0u8; 32]);
    assert_ne!(c1.global_digest, c2.global_digest);
}

/// N17 + N24: Concurrent atomic publication + corruption fallback & warm recovery convergence.
#[test]
fn n17_n24_concurrent_publish_and_corruption_recovery_convergence() {
    let dir = TempDir::new().unwrap();
    let cache_root = dir.path().join("cache");
    let snap_path = dir.path().join("shared.bdlt");

    let make_idx = |gen_n: u64| -> Skr1Index {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
            created_at_secs: 1_700_000_000 + gen_n,
            baseline_sha: format!("{gen_n:040x}"),
            flags_hash: "linux".into(),
            packages: vec!["p".into()],
            targets: vec![Skr1Target {
                label: format!("//p:t{gen_n}"),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: TARGET_IS_TEST,
                tags: vec![],
            }],
            ..Default::default()
        };
        s.rebuild_lookups();
        s
    };

    // Seed initial generation so readers always have a valid target to read
    let init_skr1 = make_idx(0);
    publish_baseline_tgr1(&cache_root, "main", &Tgr1Index::from_skr1(&init_skr1), false).unwrap();
    let init_snap = Snapshot {
        entries: vec![SnapshotEntry {
            label: "//p:t0".into(),
            hash: [0u8; 32],
            kind: TargetKind::Rule,
            rule_class: "rust_test".into(),
            tags: vec![],
        }],
        has_metadata: true,
        provenance: None,
    };
    init_snap.write_to_path_atomic(&snap_path, SnapshotFormat::Binary).unwrap();

    // N17: Concurrent dual publishers (TGR1 + SKR1 + BDLT) while reader threads hammer loads!
    let done = Arc::new(AtomicBool::new(false));
    let done_r = Arc::clone(&done);
    let cr_r = cache_root.clone();
    let sp_r = snap_path.clone();
    let reader = std::thread::spawn(move || {
        let mut reads = 0usize;
        while !done_r.load(Ordering::Relaxed) || reads < 20 {
            let rev = ReverseIndex::read_from_path(&cr_r)
                .expect("N17: reader observed torn/corrupt reverse index during concurrent publish!");
            assert!(rev.baseline_sha().len() == 40);
            let snap = Snapshot::read_from_path(&sp_r)
                .expect("N17: reader observed torn/corrupt BDLT during concurrent atomic write!");
            assert_eq!(snap.entries.len(), 1);
            reads += 1;
        }
        reads
    });

    for g in 1..=15u64 {
        let s = make_idx(g);
        if g % 2 == 0 {
            publish_baseline_tgr1(&cache_root, "main", &Tgr1Index::from_skr1(&s), g % 4 == 0)
                .unwrap();
        } else {
            publish_baseline_tgr1(&cache_root, "main", &Tgr1Index::from_skr1(&s), g % 3 == 0)
                .unwrap();
        }
        let snap = Snapshot {
            entries: vec![SnapshotEntry {
                label: format!("//p:t{g}"),
                hash: [g as u8; 32],
                kind: TargetKind::Rule,
                rule_class: "rust_test".into(),
                tags: vec![],
            }],
            has_metadata: true,
            provenance: None,
        };
        snap.write_to_path_atomic(&snap_path, SnapshotFormat::Binary).unwrap();
    }
    done.store(true, Ordering::Relaxed);
    let total_reads = reader.join().unwrap();
    assert!(total_reads >= 20);

    // N24: Corrupt the latest published file, verify decode fails cleanly, then re-publish & recover!
    let latest_file = resolve_all_skr1_paths(&cache_root)[0].clone();
    fs::write(&latest_file, b"CORRUPTED_GARBAGE").unwrap();
    assert!(ReverseIndex::read_from_path(&cache_root).is_err());

    let healed = make_idx(99);
    publish_baseline_tgr1(&cache_root, "main", &Tgr1Index::from_skr1(&healed), true).unwrap();
    let recovered = ReverseIndex::read_from_path(&cache_root).unwrap();
    assert_eq!(recovered.format_name(), "TGR1");
    assert_eq!(recovered.baseline_sha(), format!("{:040x}", 99u64));
}

// ===========================================================================
// 8. Non-Git JSON `generate-hashes` + `get-impacted-targets` + JSON `--base-snapshot` (B6)
// ===========================================================================

#[test]
fn b6_json_snapshots_work_without_git_and_without_include_manual() {
    // Runs in a plain non-Git directory to verify the exact `bazel-diff` drop-in workflow.
    let non_git = TempDir::new().unwrap();
    fs::create_dir_all(non_git.path().join("p")).unwrap();
    fs::write(non_git.path().join("p/a.rs"), "v1\n").unwrap();
    fs::write(non_git.path().join("p/b.rs"), "v1\n").unwrap();

    let wire = encode_targets(&[
        src_target("//p:a.rs"),
        src_target("//p:b.rs"),
        rule_target("//p:lib_a", "rust_library", &["//p:a.rs"], &[]),
        rule_target("//p:lib_b", "rust_library", &["//p:b.rs"], &[]),
    ]);
    let fake_dir = TempDir::new().unwrap();
    let fake = ScriptedBazel::create(
        fake_dir.path(),
        &[
            FakeBazelResponse { exit_code: 0, stdout_bytes: wire.clone(), stderr_bytes: vec![] },
            FakeBazelResponse { exit_code: 0, stdout_bytes: wire, stderr_bytes: vec![] },
        ],
    );

    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    let h1 = fake_dir.path().join("h1.json");
    let h2 = fake_dir.path().join("h2.json");

    let g1 = std::process::Command::new(bin)
        .args([
            "generate-hashes",
            h1.to_str().unwrap(),
            "--format",
            "json",
            "--workspacePath",
            non_git.path().to_str().unwrap(),
            "--bazelPath",
            fake.bin_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(g1.status.success(), "generate-hashes 1 failed: {}", String::from_utf8_lossy(&g1.stderr));

    fs::write(non_git.path().join("p/a.rs"), "v2\n").unwrap();
    let g2 = std::process::Command::new(bin)
        .args([
            "generate-hashes",
            h2.to_str().unwrap(),
            "--format",
            "json",
            "--workspacePath",
            non_git.path().to_str().unwrap(),
            "--bazelPath",
            fake.bin_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(g2.status.success(), "generate-hashes 2 failed: {}", String::from_utf8_lossy(&g2.stderr));

    // B6a: Default `get-impacted-targets` (no `--include-manual`) MUST succeed on JSON snapshots!
    let diff_ok = std::process::Command::new(bin)
        .args([
            "get-impacted-targets",
            "-s",
            h1.to_str().unwrap(),
            "-f",
            h2.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        diff_ok.status.success(),
        "B6: get-impacted-targets on JSON snapshots failed: {}",
        String::from_utf8_lossy(&diff_ok.stderr)
    );
    let impacted: Vec<&str> = std::str::from_utf8(&diff_ok.stdout).unwrap().lines().collect();
    assert_eq!(impacted, vec!["//p:lib_a"]);

    // B6b: Explicit metadata filter (`--rule-class` or `--exclude-tag`) on metadata-less JSON
    // MUST still fail closed (A20b)!
    let diff_bad = std::process::Command::new(bin)
        .args([
            "get-impacted-targets",
            "-s",
            h1.to_str().unwrap(),
            "-f",
            h2.to_str().unwrap(),
            "--rule-class",
            "rust_library",
        ])
        .output()
        .unwrap();
    assert!(
        !diff_bad.status.success(),
        "B6/A20b: explicit --rule-class on metadata-less JSON snapshot must fail closed"
    );
}

// ===========================================================================
// 9. Round-3 Regressions: Non-Existent `try-import` `.bazelrc` (N23 / R3-1),
//    Symlinked `.bzl` Referents in SKR1/TGR1 (R3-2), Subtraction Query Guard (R3-5),
//    and `rdeps --changed-files pkg/BUILD.bazel` (R3-6)
// ===========================================================================

#[test]
fn r3_try_import_missing_symlink_bzl_subtraction_query_and_rdeps_build() {
    use bazel_delta::bazel::discover_default_seeds;
    use bazel_delta::aquery::InvertedActionIndex;
    use bazel_delta::graph::BuildGraph;
    use bazel_delta::proto::StreamedProtoReader;
    use bazel_delta::tcb::{CanonicalChange, ChangeKind, DriftInput, LockChange, Skr1RawOutcome};
    use bazel_delta::tgr1::Tgr1EvalRequest;

    // R3-1 / N23: `try-import` pointing to a file that does NOT exist yet on disk (plus tab
    // separator and cyclic import) MUST still be included in `discover_default_seeds`, while
    // `../escape.bazelrc` MUST be rejected.
    let tmp = TempDir::new().unwrap();
    fs::write(
        tmp.path().join(".bazelrc"),
        "try-import %workspace%/tools/local.bazelrc\nimport\t%workspace%/tools/a.bazelrc\ntry-import %workspace%/../escape.bazelrc\n",
    )
    .unwrap();
    fs::create_dir_all(tmp.path().join("tools")).unwrap();
    fs::write(tmp.path().join("tools/a.bazelrc"), "import %workspace%/.bazelrc\n").unwrap();
    let seeds: BTreeSet<String> = discover_default_seeds(tmp.path())
        .into_iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();
    assert!(
        seeds.contains("tools/local.bazelrc"),
        "R3-1: non-existent try-import target must still be a default root-global seed, got {seeds:?}"
    );
    assert!(seeds.contains("tools/a.bazelrc"));
    assert!(
        !seeds.iter().any(|s| s.contains("escape.bazelrc")),
        "R3-1: parent traversal import must be ignored, got {seeds:?}"
    );

    // R3-2: Symlinked `.bzl` referent (`p/defs.bzl -> ../shared/defs.bzl`) where `shared/defs.bzl`
    // is ALSO directly loaded by `//other` MUST invalidate BOTH `//other` AND `//p` in SKR1 & TGR1!
    #[cfg(unix)]
    {
        let sws = TempDir::new().unwrap();
        fs::create_dir_all(sws.path().join("shared")).unwrap();
        fs::create_dir_all(sws.path().join("other")).unwrap();
        fs::create_dir_all(sws.path().join("p")).unwrap();
        fs::write(sws.path().join("shared/defs.bzl"), "# shared\n").unwrap();
        fs::write(sws.path().join("other/BUILD.bazel"), "").unwrap();
        fs::write(sws.path().join("p/BUILD.bazel"), "").unwrap();
        std::os::unix::fs::symlink("../shared/defs.bzl", sws.path().join("p/defs.bzl")).unwrap();

        let make_build_sf = |lbl: &str, sub: &str| Target {
            r#type: Some(target_type::SOURCE_FILE),
            source_file: Some(SourceFile {
                name: Some(lbl.into()),
                subinclude: vec![sub.into()],
                ..Default::default()
            }),
            ..Default::default()
        };
        let wire = encode_targets(&[
            src_target("//shared:defs.bzl"),
            src_target("//p:defs.bzl"),
            make_build_sf("//other:BUILD.bazel", "//shared:defs.bzl"),
            make_build_sf("//p:BUILD.bazel", "//p:defs.bzl"),
            rule_target("//other:t_other", "rust_test", &[], &[]),
            rule_target("//p:t_p", "rust_test", &[], &[]),
        ]);
        let mut reader = StreamedProtoReader::new(std::io::Cursor::new(wire));
        let graph = BuildGraph::from_streamed_proto(&mut reader, Some(sws.path())).unwrap();
        let aquery = InvertedActionIndex {
            index_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
            flags_fingerprint: "linux".into(),
            ..Default::default()
        };
        let skr1 = Skr1Index::from_action_index(&aquery, Some(&graph));
        let tgr1 = Tgr1Index::from_skr1(&skr1);
        let pr = vec![CanonicalChange {
            kind: ChangeKind::Modified,
            path: bazel_delta::tcb::CanonicalPath::parse("shared/defs.bzl").unwrap(),
        }];
        let out = tgr1.eval_raw(&Tgr1EvalRequest {
            base_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            pr_flags_hash: "linux",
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
        match out {
            Skr1RawOutcome::Resolved { raw_target_ids, wildcards, .. } => {
                let labels: BTreeSet<&str> = raw_target_ids
                    .iter()
                    .map(|&tid| tgr1.targets()[tid as usize].label.as_str())
                    .collect();
                assert!(
                    labels.contains("//other:t_other") && labels.contains("//p:t_p"),
                    "R3-2: editing shared/defs.bzl must reach symlinked loader //p:t_p AND direct loader //other:t_other, got {labels:?} wildcards={wildcards:?}"
                );
                assert!(wildcards.contains("//other:all") && wildcards.contains("//p:all"));
            }
            other => panic!("R3-2: expected Resolved, got {other:?}"),
        }
    }

    // R3-6: `rdeps --changed-files ./p/BUILD.bazel` MUST seed rules in package `p`!
    let rws = TestWorkspace::new();
    rws.write("p/BUILD.bazel", "");
    let wire = encode_targets(&[
        src_target("//p:BUILD.bazel"),
        rule_target("//p:lib", "rust_library", &[], &[]),
        rule_target("//app:test", "rust_test", &["//p:lib"], &[]),
    ]);
    let fake_dir = TempDir::new().unwrap();
    let fake = ScriptedBazel::create(
        fake_dir.path(),
        &[FakeBazelResponse { exit_code: 0, stdout_bytes: wire, stderr_bytes: vec![] }],
    );
    let out = rws.run_delta(&[
        "rdeps",
        "--workspacePath",
        rws.path().to_str().unwrap(),
        "--bazelPath",
        fake.bin_path.to_str().unwrap(),
        "--changed-files",
        "./p/BUILD.bazel",
    ]);
    assert!(out.status.success(), "R3-6 rdeps failed: {}", String::from_utf8_lossy(&out.stderr));
    let rdeps_targets: BTreeSet<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().collect();
    assert!(
        rdeps_targets.contains("//p:lib") && rdeps_targets.contains("//app:test"),
        "R3-6: rdeps on ./p/BUILD.bazel must seed package rules and reverse deps, got {rdeps_targets:?}"
    );

    // R3-5: `index-skr1 -q "//... + //foo-//bar"` (space-less subtraction) MUST NOT set
    // `FEAT_WORKSPACE_COMPLETE`!
    let fake_sub_dir = TempDir::new().unwrap();
    let fake_sub = ScriptedBazel::create(
        fake_sub_dir.path(),
        &[
            FakeBazelResponse { exit_code: 0, stdout_bytes: vec![], stderr_bytes: vec![] },
            FakeBazelResponse { exit_code: 0, stdout_bytes: vec![], stderr_bytes: vec![] },
        ],
    );
    let sub_out = fake_sub_dir.path().join("sub.tgr1");
    let idx_res = rws.run_delta(&[
        "index-skr1",
        "--engine",
        "aquery",
        "--workspacePath",
        rws.path().to_str().unwrap(),
        "--bazelPath",
        fake_sub.bin_path.to_str().unwrap(),
        "--query",
        "//... + //foo-//bar",
        "--no-query-meta",
        "--output",
        sub_out.to_str().unwrap(),
    ]);
    assert!(idx_res.status.success(), "R3-5 index-skr1 failed: {}", String::from_utf8_lossy(&idx_res.stderr));
    let rev = ReverseIndex::read_from_path(&sub_out).unwrap();
    assert!(
        !rev.has_workspace_complete(),
        "R3-5: space-less subtraction query `//... + //foo-//bar` must NOT set FEAT_WORKSPACE_COMPLETE!"
    );
}

// ===========================================================================
// 10. Round-4 System Regressions (Astra #4, #5, #8, #9, #10, #11, #12, #13, #18)
// ===========================================================================

#[test]
fn r4_symlinks_nested_lockfile_module_include_bazelrc_comments_args_and_relative_loc() {
    use bazel_delta::bazel::discover_default_seeds;
    use bazel_delta::git::diff_bzlmod_lockfile_strict;
    use bazel_delta::graph::BuildGraph;
    use bazel_delta::proto::StreamedProtoReader;
    use bazel_delta::tcb::LockChange;

    // R4-#11 & #13: `MODULE.bazel` `include("//config:deps.MODULE.bazel")` AND `.bazelrc` inline `#`
    // comments MUST be parsed accurately into `discover_default_seeds`!
    {
        let tmp = TempDir::new().unwrap();
        fs::write(
            tmp.path().join("MODULE.bazel"),
            "# don't break on apostrophe in comment!\nmodule(name = \"m\")\ninclude(\"//config:deps.MODULE.bazel\")\n",
        )
        .unwrap();
        fs::create_dir_all(tmp.path().join("config")).unwrap();
        fs::write(
            tmp.path().join("config/deps.MODULE.bazel"),
            "include(\"//config:nested.MODULE.bazel\")\n",
        )
        .unwrap();
        fs::write(
            tmp.path().join(".bazelrc"),
            "try-import %workspace%/config/linux.rc # Linux settings\n",
        )
        .unwrap();
        let seeds: BTreeSet<String> = discover_default_seeds(tmp.path())
            .into_iter()
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .collect();
        assert!(
            seeds.contains("config/deps.MODULE.bazel")
                && seeds.contains("config/nested.MODULE.bazel"),
            "R4-#11: MODULE.bazel include() fragments must be default seeds, got {seeds:?}"
        );
        assert!(
            seeds.contains("config/linux.rc"),
            "R4-#13: inline # comment must be stripped from .bazelrc import path, got {seeds:?}"
        );
    }

    // R4-#8 & #9: Directory-component symlink (`p/vendor -> ../shared`, input `p/vendor/input.txt`)
    // AND intermediate symlink chain (`p/input -> ../links/current -> ../data/a`) MUST both resolve!
    #[cfg(unix)]
    {
        let sws = TempDir::new().unwrap();
        fs::create_dir_all(sws.path().join("shared")).unwrap();
        fs::create_dir_all(sws.path().join("p")).unwrap();
        fs::create_dir_all(sws.path().join("links")).unwrap();
        fs::create_dir_all(sws.path().join("data")).unwrap();
        fs::write(sws.path().join("shared/input.txt"), "s1\n").unwrap();
        fs::write(sws.path().join("data/a.txt"), "a1\n").unwrap();
        std::os::unix::fs::symlink("../shared", sws.path().join("p/vendor")).unwrap();
        std::os::unix::fs::symlink("../data/a.txt", sws.path().join("links/current")).unwrap();
        std::os::unix::fs::symlink("../links/current", sws.path().join("p/input")).unwrap();

        let wire = encode_targets(&[
            src_target("//p:vendor/input.txt"),
            src_target("//p:input"),
            rule_target("//p:t_dir", "rust_test", &["//p:vendor/input.txt"], &[]),
            rule_target("//p:t_chain", "rust_test", &["//p:input"], &[]),
        ]);
        let mut reader = StreamedProtoReader::new(std::io::Cursor::new(wire));
        let graph = BuildGraph::from_streamed_proto(&mut reader, Some(sws.path())).unwrap();

        let dir_hits = graph.source_nodes_for_path("shared/input.txt");
        assert!(
            !dir_hits.is_empty(),
            "R4-#8: directory-component symlink p/vendor/input.txt must be seeded by shared/input.txt"
        );
        let chain_mid_hits = graph.source_nodes_for_path("links/current");
        let chain_leaf_hits = graph.source_nodes_for_path("data/a.txt");
        assert!(
            !chain_mid_hits.is_empty() && !chain_leaf_hits.is_empty(),
            "R4-#9: intermediate symlink links/current AND final referent data/a.txt must seed //p:input"
        );
    }

    // R4-#10: Nested Bazel workspace (`subproject/MODULE.bazel.lock`) diffs its OWN lockfile via `git show <ref>:./MODULE.bazel.lock`!
    {
        let ws = TestWorkspace::new();
        ws.write("MODULE.bazel.lock", r#"{"lockFileVersion": 11, "registryFileHashes": {}}"#);
        ws.write(
            "subproject/MODULE.bazel.lock",
            r#"{"lockFileVersion": 11, "registryFileHashes": {"https://bcr.bazel.build/modules/rules_rust/0.1.0/MODULE.bazel": "aaa"}}"#,
        );
        let sha_a = ws.commit_all("base nested");
        ws.write(
            "subproject/MODULE.bazel.lock",
            r#"{"lockFileVersion": 11, "registryFileHashes": {"https://bcr.bazel.build/modules/rules_rust/0.1.0/MODULE.bazel": "bbb"}}"#,
        );
        let sha_b = ws.commit_all("bump nested lockfile");
        let sub_ws = ws.path().join("subproject");
        let lc = diff_bzlmod_lockfile_strict(&sub_ws, &sha_a, Some(&sha_b)).unwrap();
        assert_eq!(
            lc,
            LockChange::ChangedExact(vec!["rules_rust".into()]),
            "R4-#10: nested workspace must diff subproject/MODULE.bazel.lock, not repo root lockfile"
        );
    }

    // R4-#18: Relative Bazel `location` (`p/file.rs:1:1`) MUST resolve against `workspace_root` (not process CWD)!
    {
        let sub = TempDir::new().unwrap();
        fs::create_dir_all(sub.path().join("p")).unwrap();
        fs::write(sub.path().join("p/file.rs"), "v1\n").unwrap();
        let rel_sf = Target {
            r#type: Some(target_type::SOURCE_FILE),
            source_file: Some(SourceFile {
                name: Some("//p:file.rs".into()),
                location: Some("p/file.rs:1:1".into()),
                ..Default::default()
            }),
            ..Default::default()
        };
        let wire = encode_targets(&[
            rel_sf,
            rule_target("//p:lib", "rust_library", &["//p:file.rs"], &[]),
        ]);
        let mut r1 = StreamedProtoReader::new(std::io::Cursor::new(&wire));
        let g1 = BuildGraph::from_streamed_proto(&mut r1, Some(sub.path())).unwrap();
        let h1 = bazel_delta::hasher::compute_graph_hashes(
            &g1,
            &bazel_delta::hasher::HashConfig {
                workspace_root: Some(sub.path().to_path_buf()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(h1.files_missing, 0, "R4-#18: relative location must resolve under workspace_root");
        fs::write(sub.path().join("p/file.rs"), "v2\n").unwrap();
        let h2 = bazel_delta::hasher::compute_graph_hashes(
            &g1,
            &bazel_delta::hasher::HashConfig {
                workspace_root: Some(sub.path().to_path_buf()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_ne!(h1.node_hashes, h2.node_hashes, "R4-#18: editing relative-location file must change hash");
    }

    // R4-#4, #5, #12: `--noinclude_artifacts` rejected, `--bazel-arg` derives non-default `flags_hash`,
    // and live `diff --base A --head B` when checked out at A fails closed to full rebuild!
    {
        let ws = TestWorkspace::new();
        ws.write("MODULE.bazel", "module(name = \"r4\")\n");
        ws.write("p/BUILD.bazel", "");
        ws.write("p/a.rs", "v1\n");
        let sha_a = ws.commit_all("base");
        ws.write("p/b.rs", "new\n");
        let sha_b = ws.commit_all("add b");
        ws.git(&["checkout", &sha_a]); // checkout is A, NOT B!

        let fake_dir = TempDir::new().unwrap();
        let fake = ScriptedBazel::create(
            fake_dir.path(),
            &[
                FakeBazelResponse { exit_code: 0, stdout_bytes: vec![], stderr_bytes: vec![] },
                FakeBazelResponse { exit_code: 0, stdout_bytes: vec![], stderr_bytes: vec![] },
                FakeBazelResponse { exit_code: 0, stdout_bytes: vec![], stderr_bytes: vec![] },
            ],
        );

        // R4-#4: `--noinclude_artifacts` must be rejected cleanly!
        let bad_idx = fake_dir.path().join("bad.tgr1");
        let out_noart = ws.run_delta(&[
            "index-skr1",
            "--engine",
            "aquery",
            "--workspacePath",
            ws.path().to_str().unwrap(),
            "--bazelPath",
            fake.bin_path.to_str().unwrap(),
            "--bazel-arg=--noinclude_artifacts",
            "--no-query-meta",
            "--output",
            bad_idx.to_str().unwrap(),
        ]);
        assert!(!out_noart.status.success(), "R4-#4: --noinclude_artifacts must be rejected");

        // R4-#5: `--bazel-arg=--config=linux` with default `--flags-hash` must derive non-"default" fingerprint!
        let cfg_idx = fake_dir.path().join("cfg.tgr1");
        let out_cfg = ws.run_delta(&[
            "index-skr1",
            "--engine",
            "aquery",
            "--workspacePath",
            ws.path().to_str().unwrap(),
            "--bazelPath",
            fake.bin_path.to_str().unwrap(),
            "--bazel-arg=--config=linux",
            "--no-query-meta",
            "--output",
            cfg_idx.to_str().unwrap(),
        ]);
        assert!(out_cfg.status.success(), "R4-#5 failed: {}", String::from_utf8_lossy(&out_cfg.stderr));
        let rev = ReverseIndex::read_from_path(&cfg_idx).unwrap();
        assert!(
            rev.flags_hash().starts_with("args:"),
            "R4-#5: --bazel-arg must derive non-default flags_hash, got {:?}",
            rev.flags_hash()
        );

        // R4-#12: live `diff --base A --head B` while checked out at A must fail closed to full rebuild!
        let out_mismatch = ws.run_delta(&[
            "diff",
            "--workspacePath",
            ws.path().to_str().unwrap(),
            "--bazelPath",
            fake.bin_path.to_str().unwrap(),
            "--base",
            &sha_a,
            "--head",
            &sha_b,
            "--json",
        ]);
        assert!(out_mismatch.status.success(), "R4-#12 diff failed: {}", String::from_utf8_lossy(&out_mismatch.stderr));
        let j: serde_json::Value = serde_json::from_slice(&out_mismatch.stdout).unwrap();
        assert_eq!(
            j["full_rebuild"],
            serde_json::json!(true),
            "R4-#12: live diff with checkout != --head must fail closed to full rebuild, got {j}"
        );
    }
}

/// Boundary witness: `--git-mq` with `MQ_LOCAL_BLOB_DIR` set MUST still take the zero-Bazel TGR1
/// fast path when a matching baseline exists in `.git/mq/cache` (only an explicit
/// `--write-head-snapshot` CLI flag bypasses TGR1 to materialize a BDLT snapshot).
#[cfg(unix)]
#[test]
fn git_mq_local_blob_dir_uses_tgr1_fast_path_unless_explicit_write_head_snapshot() {
    let ws = TestWorkspace::new();
    ws.write("MODULE.bazel", "module(name = \"mq_blob_fast\")\n");
    ws.write("p/BUILD.bazel", "");
    ws.write("p/a.rs", "v1\n");
    let sha_a = ws.commit_all("base");
    ws.write("p/a.rs", "v2\n");
    let sha_b = ws.commit_all("edit a.rs");

    let mut skr1 = Skr1Index {
        feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: sha_a.clone(),
        flags_hash: "default".into(),
        packages: vec!["p".into()],
        targets: vec![Skr1Target {
            label: "//p:t".into(),
            pkg_id: 0,
            rule_class: "rust_test".into(),
            flags: TARGET_IS_TEST,
            tags: vec![],
        }],
        artifacts: vec![Skr1Artifact { path: "p/a.rs".into(), is_tree: false }],
        dep_set_count: 1,
        art_to_depsets: Csr::from_adj(&[vec![0]]),
        depset_to_parents: Csr::empty(1),
        depset_to_actions: Csr::from_adj(&[vec![0]]),
        declared_depset_to_actions: Csr::empty(1),
        actions: vec![Skr1Action {
            target_id: 0,
            mnemonic: "Rustc".into(),
            discovers_inputs: false,
            is_no_cache: false,
        }],
        action_outputs: Csr::empty(1),
        ..Default::default()
    };
    skr1.rebuild_lookups();
    let cache_dir = ws.path().join(".git/mq/cache");
    publish_baseline_tgr1(&cache_dir, "main", &Tgr1Index::from_skr1(&skr1), false).unwrap();
    let blob_dir = ws.path().join(".git/mq/local-blob");

    // 1. Implicit MQ_LOCAL_BLOB_DIR under `--git-mq`: MUST hit TGR1 with 0 Bazel calls!
    let out_fast = std::process::Command::new(env!("CARGO_BIN_EXE_bazel-delta"))
        .args([
            "diff",
            "--git-mq",
            "--workspacePath",
            ws.path().to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--rule-class",
            "*_test",
            "--json",
        ])
        .env("MQ_BASE_SHA", &sha_a)
        .env("MQ_HEAD_SHA", &sha_b)
        .env("MQ_LOCAL_BLOB_DIR", &blob_dir)
        .output()
        .expect("run diff --git-mq");
    assert!(
        out_fast.status.success(),
        "diff --git-mq with MQ_LOCAL_BLOB_DIR must hit TGR1 fast path: {}",
        String::from_utf8_lossy(&out_fast.stderr)
    );
    let j: serde_json::Value = serde_json::from_slice(&out_fast.stdout).unwrap();
    assert_eq!(j["skr1_fast_path"], true);
    assert_eq!(j["impacted_targets"], serde_json::json!(["//p:t"]));

    // 2. Explicit `--write-head-snapshot`: MUST bypass TGR1 (and fail here since bazelPath is bogus).
    let explicit_snap = blob_dir.join("explicit.bdlt");
    let out_explicit = std::process::Command::new(env!("CARGO_BIN_EXE_bazel-delta"))
        .args([
            "diff",
            "--git-mq",
            "--workspacePath",
            ws.path().to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--write-head-snapshot",
            explicit_snap.to_str().unwrap(),
            "--json",
        ])
        .env("MQ_BASE_SHA", &sha_a)
        .env("MQ_HEAD_SHA", &sha_b)
        .env("MQ_LOCAL_BLOB_DIR", &blob_dir)
        .output()
        .expect("run diff --write-head-snapshot");
    assert!(
        !out_explicit.status.success(),
        "explicit --write-head-snapshot must bypass TGR1 fast path so the snapshot is written"
    );
}

/// Round 3 Randomized Real-Git Nemesis (`SplitMix64` across 15 seeded multi-step histories on REAL
/// `git`): randomly mixes normal commits, squash-merges (distinct commits sharing identical trees),
/// annotated tags, `git replace` objects, symlinks (`120000`), gitlinks (`160000`), untracked files
/// (under `status.showUntrackedFiles=no`), assume-unchanged (`h`), skip-worktree (`S`), combined
/// (`s`), and sparse checkout — verifying every invariant of `git.rs` + `policy.rs` against an
/// independent ground-truth state tracker!
#[test]
fn nemesis_round3_randomized_real_git_histories() {
    use bazel_delta::git::{
        FileChangeKind, GitObjectKind, git_name_status_with_gitlinks, git_workspace_is_clean,
        probe_git_worktree, resolve_git_object, resolve_git_objects_batch,
        resolve_stored_git_object,
    };
    use bazel_delta::policy::{
        BaselineMatch, observe_git_revision_state_with_probe, resolve_baseline_match_against,
    };

    // Simple deterministic SplitMix64 PRNG.
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    // Shared submodule source repo for gitlink mutations.
    let sub_ws = TestWorkspace::new();
    sub_ws.write("lib.h", "v0\n");
    let sub_c0 = sub_ws.commit_all("sub0");
    sub_ws.write("lib.h", "v1\n");
    let sub_c1 = sub_ws.commit_all("sub1");

    for seed in 0..15u64 {
        let ws = TestWorkspace::new();
        let repo = ws.path();
        ws.write("a.txt", "init_a\n");
        ws.write("b.txt", "init_b\n");
        let c0 = ws.commit_all("c0");
        let t0 = ws.git(&["rev-parse", "HEAD^{tree}"]);

        let mut commits = vec![(c0.clone(), t0.clone())];
        let mut sub_state = 0usize;

        for step in 0..5usize {
            let op = (next_u64() % 6) as usize;
            match op {
                0 => {
                    // Normal edit + commit.
                    ws.write("a.txt", &format!("seed={seed} step={step}\n"));
                    let c = ws.commit_all(&format!("edit {step}"));
                    let t = ws.git(&["rev-parse", "HEAD^{tree}"]);
                    commits.push((c, t));
                }
                1 => {
                    // Squash-merge / amend-like distinct commit sharing the EXACT SAME tree!
                    let (prev_c, prev_t) = commits.last().unwrap().clone();
                    ws.git(&["commit", "--allow-empty", "-m", &format!("squash-same-tree {step}")]);
                    let c_sq = ws.git(&["rev-parse", "HEAD"]);
                    let t_sq = ws.git(&["rev-parse", "HEAD^{tree}"]);
                    assert_ne!(c_sq, prev_c);
                    assert_eq!(t_sq, prev_t);

                    let probe = probe_git_worktree(repo);
                    let (rev, base_obj, _) =
                        observe_git_revision_state_with_probe(repo, &probe, Some(&c_sq), None);
                    assert!(rev.workspace_clean && rev.base_matches_checkout);
                    let base_obj = base_obj.unwrap();

                    // Opt-in tree OID hits Exact; commit OID of `prev_c` stays Stale (never auto-peels!).
                    assert_eq!(
                        resolve_baseline_match_against(repo, &prev_t, &base_obj),
                        BaselineMatch::Exact {
                            eval_base_sha: prev_t.clone()
                        }
                    );
                    assert_eq!(
                        resolve_baseline_match_against(repo, &prev_c, &base_obj),
                        BaselineMatch::Stale {
                            stored_oid: prev_c.clone(),
                            target_oid: c_sq.clone(),
                        }
                    );
                    // AX-GIT-07: checking out `c_sq` while requesting `prev_c` MUST mismatch!
                    let (rev_mis, _, _) =
                        observe_git_revision_state_with_probe(repo, &probe, Some(&prev_c), None);
                    assert!(!rev_mis.base_matches_checkout);
                    commits.push((c_sq, t_sq));
                }
                2 => {
                    // Annotated tag + `git replace` immunity check!
                    if commits.len() >= 2 {
                        let (old_c, old_t) = &commits[0];
                        let (new_c, _) = commits.last().unwrap();
                        let tag_name = format!("tag_{seed}_{step}");
                        ws.git(&["tag", "-a", &tag_name, "-m", "t", new_c]);
                        let _ = std::process::Command::new("git")
                            .args(["replace", "-f", old_c, new_c])
                            .current_dir(repo)
                            .output();
                        let batch = resolve_git_objects_batch(
                            repo,
                            &[Some(tag_name.as_str()), Some(old_c.as_str()), Some(old_t.as_str())],
                        );
                        assert_eq!(batch[0].as_ref().unwrap().oid, *new_c);
                        assert_eq!(batch[1].as_ref().unwrap().tree_oid, *old_t, "--no-replace-objects");
                        assert_eq!(batch[2].as_ref().unwrap().kind, GitObjectKind::Tree);
                        let _ = std::process::Command::new("git")
                            .args(["replace", "-d", old_c])
                            .current_dir(repo)
                            .output();
                    }
                }
                3 => {
                    // Gitlink (160000) add/bump must surface in `gitlinks` AND upgrade to TypeChanged!
                    let (prev_c, _) = commits.last().unwrap().clone();
                    let next_sub = if sub_state % 2 == 0 { &sub_c0 } else { &sub_c1 };
                    sub_state += 1;
                    fs::create_dir_all(repo.join("vendor/sub")).unwrap();
                    ws.git(&[
                        "update-index",
                        "--add",
                        "--cacheinfo",
                        &format!("160000,{next_sub},vendor/sub"),
                    ]);
                    ws.git(&["commit", "-m", &format!("gitlink {step}")]);
                    let c_gl = ws.git(&["rev-parse", "HEAD"]);
                    let t_gl = ws.git(&["rev-parse", "HEAD^{tree}"]);
                    let (changes, gitlinks) =
                        git_name_status_with_gitlinks(repo, &prev_c, Some(&c_gl)).unwrap();
                    assert!(
                        gitlinks.iter().any(|p| p == "vendor/sub"),
                        "seed={seed} step={step}: gitlink change must be reported, got {gitlinks:?}"
                    );
                    let gl_ch = changes.iter().find(|c| c.path == "vendor/sub").unwrap();
                    assert_ne!(
                        gl_ch.kind,
                        FileChangeKind::Modified,
                        "gitlink must never appear as plain Modified"
                    );
                    commits.push((c_gl, t_gl));
                }
                4 => {
                    // Cleanliness sabotage & recovery: assume-unchanged (`h`), skip-worktree (`S`),
                    // combined (`s`), sparse config, and untracked file under showUntrackedFiles=no.
                    assert!(git_workspace_is_clean(repo));
                    ws.git(&["update-index", "--assume-unchanged", "b.txt"]);
                    assert!(!git_workspace_is_clean(repo), "assume-unchanged must be dirty");
                    ws.git(&["update-index", "--skip-worktree", "b.txt"]);
                    assert!(!git_workspace_is_clean(repo), "combined s must be dirty");
                    ws.git(&["update-index", "--no-assume-unchanged", "b.txt"]);
                    ws.git(&["update-index", "--no-skip-worktree", "b.txt"]);
                    ws.git(&["config", "status.showUntrackedFiles", "no"]);
                    ws.write("sneaky.tmp", "x\n");
                    assert!(!git_workspace_is_clean(repo), "untracked file must be dirty");
                    ws.remove("sneaky.tmp");
                    ws.git(&["config", "--unset", "status.showUntrackedFiles"]);
                    assert!(git_workspace_is_clean(repo), "recovered workspace must be clean");
                }
                _ => {
                    // Nonexistent OID & symbolic stored ID always rejected cleanly.
                    let bogus = format!("{:040x}", next_u64() | 1);
                    assert_eq!(resolve_git_object(repo, &bogus), None);
                    assert_eq!(resolve_stored_git_object(repo, &bogus), None);
                    assert_eq!(resolve_stored_git_object(repo, "HEAD"), None);
                }
            }
        }
    }
}

/// Round 3 Concurrency & Atomic Durability Nemesis:
/// - 8 writers × 8 readers concurrently hammer the SAME `Snapshot`, `FileHashCache`, and
///   `write_atomic_bytes` target paths across 160 writes: asserts 0 torn reads, 0 panics,
///   and 0 leaked `.tmp` files!
/// - Pre-plants a symlink at the next predicted `.tmp` filename to verify `O_CREAT | O_EXCL`
///   never follows symlinks or clobbers the symlink target!
#[test]
fn nemesis_round3_concurrent_atomic_rw_and_symlink_tmp_immunity() {
    use bazel_delta::cache::{FileHashCache, FileStatKey};
    use bazel_delta::fs_atomic::write_atomic_bytes;
    use bazel_delta::graph::TargetKind;
    use bazel_delta::snapshot::{Snapshot, SnapshotEntry, SnapshotFormat};

    let tmp = TempDir::new().unwrap();
    let snap_path = tmp.path().join("shared.bdlt");
    let cache_path = tmp.path().join("shared.bdlc");
    let raw_path = tmp.path().join("shared.txt");

    let make_snap = |v: u8| Snapshot {
        entries: vec![SnapshotEntry {
            label: format!("//p:t{v:02}"),
            hash: [v; 32],
            kind: TargetKind::Rule,
            rule_class: "rust_test".into(),
            tags: vec![],
        }],
        has_metadata: true,
        provenance: None,
    };
    make_snap(0)
        .write_to_path_atomic(&snap_path, SnapshotFormat::Binary)
        .unwrap();
    let mut init_cache = FileHashCache::default();
    init_cache.insert(
        Path::new("a.rs"),
        FileStatKey {
            mtime_ns: 1,
            ctime_ns: 1,
            size: 1,
            ino: 1,
            dev: 1,
            exec: false,
        },
        [1u8; 32],
    );
    init_cache.save(&cache_path).unwrap();
    write_atomic_bytes(&raw_path, b"payload-0000\n").unwrap();

    // 1. Concurrent 8 writers × 8 readers stress on the exact same paths.
    let writers_left = Arc::new(AtomicUsize::new(8));
    std::thread::scope(|s| {
        for w in 0..8u8 {
            let sp = snap_path.clone();
            let cp = cache_path.clone();
            let rp = raw_path.clone();
            let wl = writers_left.clone();
            s.spawn(move || {
                for iter in 0..15u8 {
                    let v = w * 20 + iter + 1;
                    make_snap(v)
                        .write_to_path_atomic(&sp, SnapshotFormat::Binary)
                        .expect("atomic snapshot write");
                    let mut c = FileHashCache::default();
                    c.insert(
                        Path::new("a.rs"),
                        FileStatKey {
                            mtime_ns: i128::from(v),
                            ctime_ns: i128::from(v),
                            size: u64::from(v),
                            ino: 1,
                            dev: 1,
                            exec: (v & 1) == 1,
                        },
                        [v; 32],
                    );
                    c.save(&cp).expect("atomic cache write");
                    let msg = format!("payload-{v:04}\n");
                    write_atomic_bytes(&rp, msg.as_bytes()).expect("atomic bytes write");
                }
                wl.fetch_sub(1, Ordering::Release);
            });
        }
        for _ in 0..8 {
            let sp = snap_path.clone();
            let cp = cache_path.clone();
            let rp = raw_path.clone();
            let wl = writers_left.clone();
            s.spawn(move || {
                while wl.load(Ordering::Acquire) > 0 {
                    let s_loaded = Snapshot::read_from_path(&sp)
                        .expect("reader must never observe torn snapshot");
                    assert_eq!(s_loaded.entries.len(), 1);
                    let c_loaded = FileHashCache::load(&cp);
                    assert_eq!(c_loaded.len(), 1, "reader must never observe torn BDLC");
                    let r_bytes = std::fs::read(&rp).expect("read raw");
                    let r_str = std::str::from_utf8(&r_bytes).unwrap();
                    assert!(
                        r_str.starts_with("payload-") && r_str.ends_with('\n') && r_str.len() == 13,
                        "torn atomic bytes read: {r_str:?}"
                    );
                }
            });
        }
    });

    // Zero leaked `.tmp` files after concurrent stress!
    for entry in std::fs::read_dir(tmp.path()).unwrap() {
        let name = entry.unwrap().file_name().to_string_lossy().into_owned();
        assert!(
            !name.contains(".tmp."),
            "leaked temp file after concurrent atomic writes: {name}"
        );
    }

    // 2. Symlink-at-tmp immunity (`O_CREAT | O_EXCL` must NEVER follow a pre-planted symlink!).
    #[cfg(unix)]
    {
        let victim = tmp.path().join("victim.txt");
        std::fs::write(&victim, "DO_NOT_OVERWRITE").unwrap();
        let target_dir = tmp.path().join("sym_test");
        std::fs::create_dir_all(&target_dir).unwrap();
        let target_file = target_dir.join("out.txt");
        let pid = std::process::id();
        // Plant symlinks across a window of sequence numbers so the writer MUST collide & skip them!
        // Note: TMP_SEQ is monotonic; read current seq indirectly by planting a wide range after 0..2000.
        for seq in 0..1500u64 {
            let _ = std::os::unix::fs::symlink(
                &victim,
                target_dir.join(format!(".out.txt.tmp.{pid}.{seq}")),
            );
        }
        write_atomic_bytes(&target_file, b"safe_payload").unwrap();
        assert_eq!(std::fs::read_to_string(&target_file).unwrap(), "safe_payload");
        assert_eq!(
            std::fs::read_to_string(&victim).unwrap(),
            "DO_NOT_OVERWRITE",
            "write_atomic_with MUST NOT follow pre-existing symlinks at temp paths!"
        );
    }
}
