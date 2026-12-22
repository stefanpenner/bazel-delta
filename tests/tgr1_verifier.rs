//! Focused `TGR1` architectural isolation, `pruned_rdeps`, external contraction `explain_path`,
//! and subpackage-boundary precision tests.
//!
//! (Randomized `SKR1 ⊆ TGR1` differential fuzzing, structured CRC/EOF/flag corruption, and
//! multi-layer policy tests are consolidated in `tests/nemesis_model.rs`.)

use std::collections::BTreeSet;
use std::fs;

use bazel_delta::skr1::{
    Csr, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_LISTING_DEPS, FEAT_TARGET_META,
    FEAT_WORKSPACE_COMPLETE, Skr1Action, Skr1Artifact, Skr1Index, Skr1Target, TARGET_IS_TEST,
};
use bazel_delta::tcb::{CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, Skr1RawOutcome};
use bazel_delta::tgr1::{
    TGR1_FEAT_DECLARED_EXTRA, TGR1_FEAT_FILE_DEPS, TGR1_FEAT_INCLUDE_ROOTS,
    TGR1_FEAT_LISTING_DEPS, TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE,
    TGR1_TARGET_DISCOVERS_INPUTS, TGR1_TARGET_IS_MQ_BARRIER, Tgr1EvalRequest, Tgr1Index, Tgr1IndexRaw,
    Tgr1Target,
};

#[test]
fn tgr1_static_isolation_lock() {
    let src = fs::read_to_string("src/tgr1.rs").expect("read src/tgr1.rs");
    assert!(
        src.contains("#![forbid(unsafe_code)]"),
        "src/tgr1.rs must forbid unsafe_code"
    );
    for forbidden in [
        "std::fs",
        "std::process",
        "std::env",
        "std::net",
        "Command::new",
    ] {
        assert!(
            !src.contains(forbidden),
            "src/tgr1.rs must remain pure zero-I/O TCB (found `{forbidden}`)"
        );
    }
    for (idx, line) in src.lines().enumerate() {
        assert!(
            line.len() <= 110,
            "src/tgr1.rs:{} exceeds 110-char human review width ({})",
            idx + 1,
            line.len()
        );
    }
}

#[test]
fn p0_1_pruned_generated_header_reaches_dirty_consumer_via_pruned_rdeps() {
    let idx = Tgr1Index::admit(Tgr1IndexRaw {
        feature_flags: TGR1_FEAT_DECLARED_EXTRA
            | TGR1_FEAT_FILE_DEPS
            | TGR1_FEAT_LISTING_DEPS
            | TGR1_FEAT_INCLUDE_ROOTS
            | TGR1_FEAT_TARGET_META
            | TGR1_FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "linux".into(),
        packages: vec!["app".into(), "proto".into()],
        targets: vec![
            Tgr1Target {
                label: "//proto:gen".into(),
                pkg_id: 1,
                rule_class: "genrule".into(),
                flags: 0,
                tags: vec![],
            },
            Tgr1Target {
                label: "//app:cc_bin".into(),
                pkg_id: 0,
                rule_class: "cc_binary".into(),
                flags: TGR1_TARGET_DISCOVERS_INPUTS,
                tags: vec![],
            },
        ],
        suite_members: Csr::empty(2),
        target_rdeps: Csr::empty(2),
        pruned_rdeps: Csr::from_adj(&[vec![1], vec![]]),
        file_paths: vec!["app/a.cc".into(), "proto/a.proto".into()],
        file_targets: Csr::from_adj(&[vec![1], vec![0]]),
        ..Default::default()
    })
    .expect("valid TGR1");

    let raw = idx.to_bytes();
    let decoded = Tgr1Index::from_bytes(&raw).expect("roundtrip TGR1");
    let zst = zstd::encode_all(&raw[..], 3).unwrap();
    let decoded_zst = Tgr1Index::from_bytes(&zst).expect("roundtrip TGR1 zstd");
    assert_eq!(decoded.targets(), decoded_zst.targets());

    let pr = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("proto/a.proto").unwrap(),
    }];

    // Exact-SHA: pruned generated header edge is NOT traversed (precision!).
    let req_exact = Tgr1EvalRequest {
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
    };
    match decoded.eval_raw(&req_exact) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert_eq!(raw_target_ids, BTreeSet::from([0]));
        }
        other => panic!("expected Resolved exact-SHA, got {other:?}"),
    }

    // Stale drift touching `app/a.cc` marks `//app:cc_bin` dirty -> `pruned_rdeps` MUST reach `1`!
    let drift = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("app/a.cc").unwrap(),
    }];
    let req_stale = Tgr1EvalRequest {
        base_sha: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
        drift: DriftInput::Available(&drift),
        ..req_exact
    };
    match decoded.eval_raw(&req_stale) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert_eq!(raw_target_ids, BTreeSet::from([0, 1]));
        }
        other => panic!("expected Resolved stale-drift, got {other:?}"),
    }

    // Without FEAT_DECLARED_EXTRA, stale drift hitting DISCOVERS_INPUTS MUST Fallback!
    let no_extra = Tgr1Index::admit(Tgr1IndexRaw {
        feature_flags: TGR1_FEAT_FILE_DEPS
            | TGR1_FEAT_LISTING_DEPS
            | TGR1_FEAT_INCLUDE_ROOTS
            | TGR1_FEAT_TARGET_META
            | TGR1_FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "linux".into(),
        packages: vec!["app".into(), "proto".into()],
        targets: decoded.targets().to_vec(),
        suite_members: decoded.suite_members().clone(),
        target_rdeps: decoded.target_rdeps().clone(),
        pruned_rdeps: decoded.pruned_rdeps().clone(),
        file_paths: decoded.file_paths().to_vec(),
        file_targets: decoded.file_targets().clone(),
        ..Default::default()
    })
    .expect("valid TGR1 without declared extra");
    assert!(matches!(no_extra.eval_raw(&req_stale), Skr1RawOutcome::Fallback(_)));
}

#[test]
fn p0_3_external_contraction_preserves_source_seeds_and_cross_external_chains() {
    let mut skr1 = Skr1Index {
        feature_flags: FEAT_FILE_DEPS
            | FEAT_LISTING_DEPS
            | FEAT_INCLUDE_ROOTS
            | FEAT_TARGET_META
            | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "linux".into(),
        packages: vec!["app".into(), "core".into()],
        targets: vec![
            Skr1Target {
                label: "//core:tool".into(),
                pkg_id: 1,
                rule_class: "rust_binary".into(),
                flags: 0,
                tags: vec![],
            },
            Skr1Target {
                label: "@@ext//:mid".into(),
                pkg_id: 0,
                rule_class: "genrule".into(),
                flags: 0,
                tags: vec![],
            },
            Skr1Target {
                label: "//app:test".into(),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: TARGET_IS_TEST,
                tags: vec![],
            },
        ],
        artifacts: vec![
            Skr1Artifact { path: "core/t.rs".into(), is_tree: false },
            Skr1Artifact { path: "p/x.txt".into(), is_tree: false },
            Skr1Artifact { path: "".into(), is_tree: false },
            Skr1Artifact { path: "".into(), is_tree: false },
        ],
        dep_set_count: 3,
        art_to_depsets: Csr::from_adj(&[vec![0], vec![1], vec![1], vec![2]]),
        depset_to_parents: Csr::empty(3),
        depset_to_actions: Csr::from_adj(&[vec![0], vec![1], vec![2]]),
        declared_depset_to_actions: Csr::empty(3),
        actions: vec![
            Skr1Action { target_id: 0, mnemonic: "Rustc".into(), discovers_inputs: false, is_no_cache: false },
            Skr1Action { target_id: 1, mnemonic: "Gen".into(), discovers_inputs: false, is_no_cache: false },
            Skr1Action { target_id: 2, mnemonic: "Test".into(), discovers_inputs: false, is_no_cache: false },
        ],
        action_outputs: Csr::from_adj(&[vec![2], vec![3], vec![]]),
        ..Default::default()
    };
    skr1.rebuild_lookups();

    let tgr1 = Tgr1Index::from_skr1(&skr1);
    assert_eq!(tgr1.targets().len(), 2, "external @@ext//:mid must be contracted out");

    let chain_x = tgr1
        .explain_path("p/x.txt", "//app:test")
        .expect("P0-3: p/x.txt must contract directly to //app:test");
    assert_eq!(chain_x, vec!["p/x.txt", "//app:test"]);

    let chain_t = tgr1
        .explain_path("core/t.rs", "//app:test")
        .expect("I3: core/t.rs -> //core:tool -> //app:test must survive contraction");
    assert_eq!(chain_t, vec!["core/t.rs", "//core:tool", "//app:test"]);
}

#[test]
fn added_file_in_subpackage_stops_dir_listing_at_subpackage_boundary_but_keeps_cpp_include_roots() {
    let idx = Tgr1Index::admit(Tgr1IndexRaw {
        feature_flags: TGR1_FEAT_FILE_DEPS
            | TGR1_FEAT_LISTING_DEPS
            | TGR1_FEAT_INCLUDE_ROOTS
            | TGR1_FEAT_TARGET_META
            | TGR1_FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "rbe-verify".into(),
        packages: vec!["".into(), "cpp".into(), "crates/a".into()],
        targets: vec![
            Tgr1Target {
                label: "//:mq_barrier_inputs".into(),
                pkg_id: 0,
                rule_class: "filegroup".into(),
                flags: TGR1_TARGET_IS_MQ_BARRIER,
                tags: vec!["mq-barrier".into()],
            },
            Tgr1Target {
                label: "//cpp:app".into(),
                pkg_id: 1,
                rule_class: "cc_binary".into(),
                flags: TGR1_TARGET_DISCOVERS_INPUTS,
                tags: vec![],
            },
            Tgr1Target {
                label: "//crates/a:lib".into(),
                pkg_id: 2,
                rule_class: "rust_library".into(),
                flags: 0,
                tags: vec![],
            },
        ],
        suite_members: Csr::from_adj(&[vec![], vec![], vec![]]),
        target_rdeps: Csr::from_adj(&[vec![], vec![], vec![]]),
        pruned_rdeps: Csr::from_adj(&[vec![], vec![], vec![]]),
        dir_paths: vec!["".into(), "crates/a".into()],
        dir_listing_pkgs: Csr::from_adj(&[vec![0], vec![2]]),
        dir_listing_targets: Csr::from_adj(&[vec![], vec![]]),
        dir_include_targets: Csr::from_adj(&[vec![1], vec![]]),
        dir_tree_targets: Csr::from_adj(&[vec![], vec![]]),
        ..Default::default()
    })
    .expect("valid TGR1");

    let add_rs = [CanonicalChange {
        kind: ChangeKind::Added,
        path: CanonicalPath::parse("crates/a/src/new.rs").unwrap(),
    }];
    match idx.eval_raw(&Tgr1EvalRequest {
        base_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        pr_flags_hash: "rbe-verify",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &add_rs,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: true,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, wildcards, .. } => {
            assert!(raw_target_ids.contains(&2), "must seed //crates/a:lib");
            assert!(raw_target_ids.contains(&1), "must keep cross-pkg C++ -iquote . target //cpp:app");
            assert!(
                !raw_target_ids.contains(&0),
                "must NOT cross subpackage boundary into root //:mq_barrier_inputs!"
            );
            assert_eq!(wildcards, BTreeSet::from(["//crates/a:all".to_string()]));
        }
        other => panic!("expected Resolved, got {other:?}"),
    }
}

#[test]
fn tgr1_admit_rejects_unsorted_keys_reserved_bits_and_bad_csrs() {
    let base_valid = || Tgr1IndexRaw {
        feature_flags: TGR1_FEAT_TARGET_META | TGR1_FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "linux".into(),
        packages: vec!["a".into(), "b".into()],
        targets: vec![Tgr1Target {
            label: "//a:t".into(),
            pkg_id: 0,
            rule_class: "rust_test".into(),
            flags: 0,
            tags: vec![],
        }],
        suite_members: Csr::empty(1),
        target_rdeps: Csr::empty(1),
        pruned_rdeps: Csr::empty(1),
        ..Default::default()
    };
    assert!(Tgr1Index::admit(base_valid()).is_ok());

    let mut bad_feat = base_valid();
    bad_feat.feature_flags |= 1 << 30;
    assert!(Tgr1Index::admit(bad_feat).is_err(), "reserved feature bits must fail admission");

    let mut bad_order = base_valid();
    bad_order.packages = vec!["b".into(), "a".into()];
    assert!(Tgr1Index::admit(bad_order).is_err(), "unsorted packages must fail admission");

    let mut bad_pkg = base_valid();
    bad_pkg.targets[0].pkg_id = 99;
    assert!(Tgr1Index::admit(bad_pkg).is_err(), "out-of-bounds pkg_id must fail admission");

    let mut bad_csr = base_valid();
    bad_csr.target_rdeps = Csr { offsets: vec![0, 1], edges: vec![42] };
    assert!(Tgr1Index::admit(bad_csr).is_err(), "out-of-bounds CSR edge must fail admission");
}
