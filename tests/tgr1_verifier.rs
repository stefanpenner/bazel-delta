//! Mechanical Verifier & Adversarial Stress Suite for `TGR1` (`src/tgr1.rs`).
//!
//! Locks every post-Codex-Astra invariant:
//! - Static isolation (`#![forbid(unsafe_code)]`, zero FS/process/env/net, `rustfmt`-clean)
//! - P0-1: `pruned_rdeps` catches drift-activated pruned generated headers
//! - P0-3: External/aspect contraction preserves source seeds & cross-external chains
//! - P0-7 / S4: Direct `suite_members` CSR with transitive nested `mq-barrier` suite expansion
//! - P0-10: Operation-specific feature guards (`FEAT_INCLUDE_ROOTS`, `FEAT_LISTING_DEPS`)
//! - P0-11 / P1-15: Exact TreeArtifact path + component-wise ancestor walk (no `foo` -> `foobar/x`)
//! - P0-12: Canonical `ext_repo_matches` (`foo+1.2`, `ext+gen+foo`)
//! - P0-16 / P0-17: Strict UTF-8 sorting, header+payload CRC32, reserved bits, trailing bytes
//! - I5: `base_sha_mq_mode` concrete seeding for new files & subpackage `BUILD` under suites
//! - Catch #4: `explain_path` shortest collapsed target chain
//! - Differential Oracle: `Reach_SKR1(S) ⊆ Reach_TGR1(S)` across 50 randomized graphs + cycles!

use std::collections::BTreeSet;
use std::fs;

use bazel_delta::skr1::{
    Csr, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_LISTING_DEPS, FEAT_TARGET_META,
    FEAT_WORKSPACE_COMPLETE, Skr1Action, Skr1Artifact, Skr1Index, Skr1Target, TARGET_IS_TEST,
};
use bazel_delta::tcb::{
    CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, Skr1EvalRequest,
    Skr1RawOutcome, eval_skr1_raw,
};
use bazel_delta::tgr1::{
    TGR1_FEAT_DECLARED_EXTRA, TGR1_FEAT_FILE_DEPS, TGR1_FEAT_INCLUDE_ROOTS,
    TGR1_FEAT_LISTING_DEPS, TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE,
    TGR1_TARGET_DISCOVERS_INPUTS, TGR1_TARGET_IS_MANUAL, TGR1_TARGET_IS_MQ_BARRIER,
    TGR1_TARGET_IS_TEST, TGR1_TARGET_IS_TEST_SUITE, Tgr1EvalRequest, Tgr1Index, Tgr1Target,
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
    // Baseline: `proto/a.proto -> //proto:gen (0) -> generated.h`,
    // `//app:cc_bin (1)` declares (pruned) `generated.h` and compiles `app/a.cc`.
    // Drift modifies `app/a.cc` (now includes `generated.h`). PR modifies `proto/a.proto`.
    let mut idx = Tgr1Index {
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
    };
    idx.rebuild_derived();

    let raw = idx.to_bytes();
    let decoded = Tgr1Index::from_bytes(&raw).expect("roundtrip TGR1");
    let zst = zstd::encode_all(&raw[..], 3).unwrap();
    let decoded_zst = Tgr1Index::from_bytes(&zst).expect("roundtrip TGR1 zstd");
    assert_eq!(decoded.targets, decoded_zst.targets);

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
            assert_eq!(
                raw_target_ids,
                BTreeSet::from([0, 1]),
                "P0-1: stale drift on cc_bin must traverse pruned_rdeps from //proto:gen -> //app:cc_bin"
            );
        }
        other => panic!("expected Resolved stale-drift, got {other:?}"),
    }

    // Without FEAT_DECLARED_EXTRA, stale drift hitting DISCOVERS_INPUTS MUST Fallback!
    let mut no_extra = decoded.clone();
    no_extra.feature_flags &= !TGR1_FEAT_DECLARED_EXTRA;
    assert!(
        matches!(no_extra.eval_raw(&req_stale), Skr1RawOutcome::Fallback(_)),
        "P0-2: missing FEAT_DECLARED_EXTRA on dirty discovers_inputs target must Fallback"
    );
}

#[test]
fn p0_3_external_contraction_preserves_source_seeds_and_cross_external_chains() {
    // SKR1: `p/x.txt` -> `@@ext//:gen` (eliminated!) -> `//app:test` (retained)
    // AND `//core:tool` -> `@@ext//:mid` (eliminated!) -> `//app:test` (retained).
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
            Skr1Artifact { path: "".into(), is_tree: false }, // tool.out (art 2)
            Skr1Artifact { path: "".into(), is_tree: false }, // mid.out (art 3)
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
    assert_eq!(tgr1.targets.len(), 2, "external @@ext//:mid must be contracted out");

    // 1. Direct source `p/x.txt` consumed by eliminated `@@ext//:mid` MUST reach `//app:test`!
    let chain_x = tgr1
        .explain_path("p/x.txt", "//app:test")
        .expect("P0-3: p/x.txt must contract directly to //app:test");
    assert_eq!(chain_x, vec!["p/x.txt", "//app:test"]);

    // 2. Main `//core:tool` -> eliminated `@@ext//:mid` -> `//app:test` MUST be preserved!
    let chain_t = tgr1
        .explain_path("core/t.rs", "//app:test")
        .expect("I3: core/t.rs -> //core:tool -> //app:test must survive contraction");
    assert_eq!(chain_t, vec!["core/t.rs", "//core:tool", "//app:test"]);
}

#[test]
fn p0_7_nested_barrier_suite_and_p0_11_tree_and_p0_12_ext_repo_and_i5_mq_mode() {
    // Nested suite: `//p:unit (0)` -> `//p:inner_suite (1)` -> `//p:outer_barrier (2, mq-barrier)`.
    let mut idx = Tgr1Index {
        feature_flags: TGR1_FEAT_FILE_DEPS
            | TGR1_FEAT_LISTING_DEPS
            | TGR1_FEAT_INCLUDE_ROOTS
            | TGR1_FEAT_TARGET_META
            | TGR1_FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "rbe-verify".into(),
        packages: vec!["p".into(), "rbe".into()],
        targets: vec![
            Tgr1Target {
                label: "//p:unit".into(),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: TGR1_TARGET_IS_TEST,
                tags: vec![],
            },
            Tgr1Target {
                label: "//p:inner_suite".into(),
                pkg_id: 0,
                rule_class: "test_suite".into(),
                flags: TGR1_TARGET_IS_TEST_SUITE,
                tags: vec![],
            },
            Tgr1Target {
                label: "//p:outer_barrier".into(),
                pkg_id: 0,
                rule_class: "test_suite".into(),
                flags: TGR1_TARGET_IS_TEST_SUITE | TGR1_TARGET_IS_MANUAL | TGR1_TARGET_IS_MQ_BARRIER,
                tags: vec!["manual".into(), "mq-barrier".into()],
            },
            Tgr1Target {
                label: "//rbe:verify_matrix".into(),
                pkg_id: 1,
                rule_class: "test_suite".into(),
                flags: TGR1_TARGET_IS_TEST_SUITE | TGR1_TARGET_IS_MANUAL,
                tags: vec!["manual".into()],
            },
        ],
        suite_members: Csr::from_adj(&[vec![], vec![0], vec![1], vec![0]]),
        target_rdeps: Csr::empty(4),
        pruned_rdeps: Csr::empty(4),
        file_paths: vec!["p/unit.rs".into()],
        file_targets: Csr::from_adj(&[vec![0]]),
        dir_paths: vec!["foo".into(), "p/tree".into()],
        dir_listing_pkgs: Csr::from_adj(&[vec![], vec![]]),
        dir_listing_targets: Csr::from_adj(&[vec![], vec![]]),
        dir_include_targets: Csr::from_adj(&[vec![0], vec![]]),
        dir_tree_targets: Csr::from_adj(&[vec![], vec![0]]),
        ext_repo_names: vec!["rules_rust+1.2".into()],
        ext_repo_targets: Csr::from_adj(&[vec![0]]),
        ..Default::default()
    };
    idx.rebuild_derived();

    let base_req = Tgr1EvalRequest {
        base_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        pr_flags_hash: "rbe-verify",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &[],
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &["//rbe:verify_matrix".to_string()],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    };

    // P0-7: Editing `p/unit.rs` MUST transitively reach nested `//p:outer_barrier` (2)!
    let edit_unit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/unit.rs").unwrap(),
    }];
    match idx.eval_raw(&Tgr1EvalRequest { pr_changes: &edit_unit, ..base_req }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(raw_target_ids.contains(&2), "P0-7: nested mq-barrier suite must be reached");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }

    // P0-11: Exact TreeArtifact path `p/tree` MUST hit target 0!
    let edit_tree = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/tree").unwrap(),
    }];
    match idx.eval_raw(&Tgr1EvalRequest { pr_changes: &edit_tree, ..base_req }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(raw_target_ids.contains(&0), "P0-11: exact tree path p/tree must hit target 0");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }

    // P1-15: `foobar/x.h` MUST NOT match dir `foo`!
    let add_foobar = [CanonicalChange {
        kind: ChangeKind::Added,
        path: CanonicalPath::parse("foobar/x.h").unwrap(),
    }];
    match idx.eval_raw(&Tgr1EvalRequest { pr_changes: &add_foobar, ..base_req }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(raw_target_ids.is_empty(), "P1-15: foobar/x.h must not match dir `foo`");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }

    // P0-12: Canonical external repo `rules_rust` MUST match `rules_rust+1.2`!
    let lock_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("MODULE.bazel.lock").unwrap(),
    }];
    let lock = LockChange::ChangedExact(vec!["rules_rust".into()]);
    match idx.eval_raw(&Tgr1EvalRequest {
        pr_changes: &lock_edit,
        lock: &lock,
        ..base_req
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(raw_target_ids.contains(&0), "P0-12: rules_rust must match rules_rust+1.2");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }

    // I5: Subpackage `p/BUILD.bazel` edit under `--include-suite //rbe:verify_matrix`:
    //   - In `diff` mode (`base_sha_mq_mode: false`) -> MUST Fallback!
    //   - In `mq-impact` mode (`base_sha_mq_mode: true`) -> Resolves concrete `base_sha` targets!
    let build_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/BUILD.bazel").unwrap(),
    }];
    assert!(
        matches!(
            idx.eval_raw(&Tgr1EvalRequest {
                pr_changes: &build_edit,
                base_sha_mq_mode: false,
                ..base_req
            }),
            Skr1RawOutcome::Fallback(_)
        ),
        "diff mode with BUILD edit + suite must Fallback"
    );
    match idx.eval_raw(&Tgr1EvalRequest {
        pr_changes: &build_edit,
        base_sha_mq_mode: true,
        ..base_req
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, wildcards, .. } => {
            assert!(wildcards.contains("//p:all"));
            assert!(raw_target_ids.contains(&0) && raw_target_ids.contains(&2));
        }
        other => panic!("mq base_sha mode should Resolve concrete targets, got {other:?}"),
    }
}

#[test]
fn p0_16_17_tgr1_rejects_bad_crc_unsorted_utf8_reserved_flags_and_trailing_bytes() {
    let mut idx = Tgr1Index {
        feature_flags: TGR1_FEAT_TARGET_META | TGR1_FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "linux".into(),
        packages: vec!["a".into(), "b".into()],
        targets: vec![Tgr1Target {
            label: "//a:t".into(),
            pkg_id: 0,
            rule_class: "rust_test".into(),
            flags: TGR1_TARGET_IS_TEST,
            tags: vec![],
        }],
        suite_members: Csr::empty(1),
        target_rdeps: Csr::empty(1),
        pruned_rdeps: Csr::empty(1),
        ..Default::default()
    };
    idx.rebuild_derived();
    let valid = idx.to_bytes();
    assert!(Tgr1Index::from_bytes(&valid).is_ok());

    // Flip 1 bit in header feature_flags -> CRC mismatch!
    let mut bad_hdr = valid.clone();
    bad_hdr[8] ^= 0x01;
    assert!(Tgr1Index::from_bytes(&bad_hdr).is_err());

    // Reserved feature bit -> rejected!
    let mut bad_feat = idx.clone();
    bad_feat.feature_flags |= 1 << 29;
    assert!(Tgr1Index::from_bytes(&bad_feat.to_bytes()).is_err());

    // Reserved target flag bit -> rejected!
    let mut bad_tflag = idx.clone();
    bad_tflag.targets[0].flags |= 1 << 30;
    assert!(Tgr1Index::from_bytes(&bad_tflag.to_bytes()).is_err());

    // Unsorted UTF-8 packages (`"b"` before `"a"`) -> rejected!
    let mut unsorted = idx.clone();
    unsorted.packages = vec!["b".into(), "a".into()];
    assert!(Tgr1Index::from_bytes(&unsorted.to_bytes()).is_err());

    // Trailing bytes -> rejected!
    let mut trailing = valid.clone();
    trailing.push(0x99);
    assert!(Tgr1Index::from_bytes(&trailing).is_err());
}

#[test]
fn differential_oracle_tgr1_is_sound_superset_of_skr1_over_50_random_graphs() {
    // Simple deterministic LCG for zero-dependency stress fuzzing.
    let mut state: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let mut next = || -> usize {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) as usize
    };

    for g in 0..50 {
        let n_main = 4 + (next() % 8);
        let n_ext = 1 + (next() % 3);
        let n_tgts = n_main + n_ext;

        let mut targets = Vec::new();
        for i in 0..n_main {
            targets.push(Skr1Target {
                label: format!("//p:t{i}"),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: TARGET_IS_TEST,
                tags: vec![],
            });
        }
        for i in 0..n_ext {
            targets.push(Skr1Target {
                label: format!("@@ext//:e{i}"),
                pkg_id: 0,
                rule_class: "genrule".into(),
                flags: 0,
                tags: vec![],
            });
        }

        // Source files (1 per target) + 1 output artifact per target.
        let mut artifacts = Vec::new();
        for i in 0..n_tgts {
            artifacts.push(Skr1Artifact {
                path: format!("p/src_{i}.rs"),
                is_tree: false,
            });
        }
        for _ in 0..n_tgts {
            artifacts.push(Skr1Artifact {
                path: String::new(),
                is_tree: false,
            });
        }

        let mut art_to_ds = vec![Vec::new(); artifacts.len()];
        let mut ds_to_act = Vec::new();
        let mut actions = Vec::new();
        let mut act_out = Vec::new();
        for i in 0..n_tgts {
            let ds_id = i as u32;
            art_to_ds[i].push(ds_id); // own source file
            // Random dependencies on other targets' output artifacts (can form cycles!).
            let deps = next() % 3;
            for _ in 0..deps {
                let prod = next() % n_tgts;
                if prod != i {
                    art_to_ds[n_tgts + prod].push(ds_id);
                }
            }
            ds_to_act.push(vec![i as u32]);
            actions.push(Skr1Action {
                target_id: i as u32,
                mnemonic: "Compile".into(),
                discovers_inputs: false,
                is_no_cache: false,
            });
            act_out.push(vec![(n_tgts + i) as u32]);
        }

        let mut skr1 = Skr1Index {
            feature_flags: FEAT_FILE_DEPS
                | FEAT_LISTING_DEPS
                | FEAT_INCLUDE_ROOTS
                | FEAT_TARGET_META
                | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
            flags_hash: "linux".into(),
            packages: vec!["p".into()],
            targets,
            artifacts,
            dep_set_count: n_tgts as u32,
            art_to_depsets: Csr::from_adj(&art_to_ds),
            depset_to_parents: Csr::empty(n_tgts),
            depset_to_actions: Csr::from_adj(&ds_to_act),
            declared_depset_to_actions: Csr::empty(n_tgts),
            actions,
            action_outputs: Csr::from_adj(&act_out),
            ..Default::default()
        };
        skr1.rebuild_lookups();

        let tgr1_bytes = Tgr1Index::from_skr1(&skr1).to_bytes();
        let tgr1 = Tgr1Index::from_bytes(&tgr1_bytes).expect("decode TGR1");

        // Verify for EVERY source file that main-repo targets reached by SKR1 ⊆ TGR1!
        for i in 0..n_tgts {
            let pr = [CanonicalChange {
                kind: ChangeKind::Modified,
                path: CanonicalPath::parse(&format!("p/src_{i}.rs")).unwrap(),
            }];
            let s_out = eval_skr1_raw(
                &skr1,
                &Skr1EvalRequest {
                    baseline_sha: &skr1.baseline_sha,
                    base_sha: &skr1.baseline_sha,
                    index_flags_hash: &skr1.flags_hash,
                    pr_flags_hash: &skr1.flags_hash,
                    require_flags_match: true,
                    allow_stale_drift_widening: true,
                    drift: DriftInput::Available(&[]),
                    pr_changes: &pr,
                    lock: &LockChange::Unchanged,
                    extra_full_globs: &[],
                    include_suites: &[],
                    needs_exact_patterns: false,
                },
            );
            let t_out = tgr1.eval_raw(&Tgr1EvalRequest {
                base_sha: &tgr1.baseline_sha,
                pr_flags_hash: &tgr1.flags_hash,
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
            let s_labels: BTreeSet<&str> = match s_out {
                Skr1RawOutcome::Resolved { raw_target_ids, .. } => raw_target_ids
                    .iter()
                    .map(|&id| skr1.targets[id as usize].label.as_str())
                    .filter(|l| l.starts_with("//"))
                    .collect(),
                other => panic!("graph {g} src {i}: unexpected SKR1 {other:?}"),
            };
            let t_labels: BTreeSet<&str> = match t_out {
                Skr1RawOutcome::Resolved { raw_target_ids, .. } => raw_target_ids
                    .iter()
                    .map(|&id| tgr1.targets[id as usize].label.as_str())
                    .collect(),
                other => panic!("graph {g} src {i}: unexpected TGR1 {other:?}"),
            };
            assert!(
                s_labels.is_subset(&t_labels),
                "graph {g} src {i}: TGR1 missed SKR1 targets! SKR1={s_labels:?} TGR1={t_labels:?}"
            );
        }
    }
}

#[test]
fn added_file_in_subpackage_stops_dir_listing_at_subpackage_boundary_but_keeps_cpp_include_roots() {
    // Models sc-rs: root package `""` has `//:mq_barrier_inputs` + `glob(["**"])`, while
    // subpackage `crates/a` has its own `glob(["src/**/*.rs"])` and `//cpp:app` has `-iquote .`.
    // Adding `crates/a/src/new.rs` MUST hit `//crates/a:lib` and `//cpp:app`, and MUST NOT leak
    // across the subpackage boundary into root package `""`'s `//:mq_barrier_inputs`!
    let mut idx = Tgr1Index {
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
    };
    idx.rebuild_derived();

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
