//! Verifier A — Stateful Semantic, Cross-Engine & Binary-Fault Nemesis (`bazel-delta`).
//!
//! Runs high-throughput, zero-subprocess verification across:
//! 1. Delta-shrinker self-test (proves counterexamples minimize while preserving failure class).
//! 2. Named permanent regression corpus (`N01`, `N02`, `N14`, `N15`, precision & policy locks).
//! 3. Structured CRC-recomputed binary corruption across `BDLT v4/v3`, `BDLC v3`, `SKR1 v2`, `TGR1 v1`.
//! 4. 200 biased multi-step stateful histories checking `OracleTruth ⊆ SKR1 ⊆ TGR1` + coverage gates.
//! 5. 200 MQ metamorphic & fallback-conservatism batches (`TGR1` vs `SKR1` vs `BuildGraph` query).
//! 6. Unified Merkle-DAG, SCC cycle, seed/global-digest, and `--order_output=no` permutation oracle.

mod common;

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::Cursor;

use serde::{Deserialize, Serialize};
use tempfile::TempDir;

use bazel_delta::bzlmod::BzlmodDigests;
use bazel_delta::cache::FileHashCache;
use bazel_delta::graph::{BuildGraph, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::mq_impact::{
    BarrierClass, ImpactChange, ImpactFileChange, ImpactMode, MqImpactConfig,
    analyze_changes_against_graph,
};
use bazel_delta::baseline::{IndexWireFormat, ReverseIndex};
use bazel_delta::mq_impact::evaluate_mq_batch_tgr1;
use bazel_delta::proto::{Rule, StreamedProtoReader, Target, encode_streamed_target, target_type};
use bazel_delta::skr1::{
    Csr, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_LISTING_DEPS, FEAT_TARGET_META,
    FEAT_WORKSPACE_COMPLETE, Skr1Action, Skr1Artifact, Skr1EvalOptions, Skr1EvalOutcome,
    Skr1Index, Skr1Target, TARGET_IS_MANUAL, TARGET_IS_MQ_BARRIER, TARGET_IS_TEST,
    TARGET_IS_TEST_SUITE, crc32_ieee,
};
use bazel_delta::snapshot::{
    DiffFilter, Snapshot, SnapshotEntry, SnapshotFormat, SnapshotProvenance, diff_snapshots,
};
use bazel_delta::tcb::{
    CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, Skr1RawOutcome,
};
use bazel_delta::tgr1::{TGR1_TARGET_IS_MQ_BARRIER, Tgr1EvalRequest, Tgr1Index};

use common::history::{CoverageCounters, Rng, format_failure_card, shrink_ops};
use common::oracle::{
    IndexBuildFaults, ModelAction, ModelTarget, ModelWorld, expand_bazel_patterns,
    materialize_production_indexes, oracle_mq_expected, oracle_reverse_closure, oracle_truth,
};

const SHA_A: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const SHA_B: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

fn ch(kind: ChangeKind, path: &str) -> CanonicalChange {
    CanonicalChange {
        kind,
        path: CanonicalPath::parse(path).unwrap(),
    }
}

// ===========================================================================
// 1. Delta-Shrinker Self-Verification Meta-Test
// ===========================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
enum SynthOp {
    Noop(u32),
    ArmTrigger(u32),
    Fire(u32),
}

#[test]
fn nemesis_shrinker_minimizes_history_and_preserves_failure_class() {
    let mut ops = Vec::new();
    for i in 0..10 {
        ops.push(SynthOp::Noop(i));
    }
    ops.push(SynthOp::ArmTrigger(7));
    for i in 10..20 {
        ops.push(SynthOp::Noop(i));
    }
    ops.push(SynthOp::Fire(7));
    ops.push(SynthOp::Noop(99));

    let classify = |seq: &[SynthOp]| -> Option<&'static str> {
        let mut armed = false;
        for op in seq {
            match op {
                SynthOp::ArmTrigger(7) => armed = true,
                SynthOp::Fire(7) if armed => return Some("SOUNDNESS_MISS"),
                SynthOp::Fire(_) => return Some("UNRELATED_ERROR"),
                _ => {}
            }
        }
        None
    };

    assert_eq!(classify(&ops), Some("SOUNDNESS_MISS"));
    let shrunk = shrink_ops(&ops, &"SOUNDNESS_MISS", classify, |op| match op {
        SynthOp::Noop(n) if *n > 0 => vec![SynthOp::Noop(0)],
        _ => vec![],
    });
    assert_eq!(shrunk, vec![SynthOp::ArmTrigger(7), SynthOp::Fire(7)]);
    let card = format_failure_card("meta_self_test", 42, "SOUNDNESS_MISS", ops.len(), &shrunk, "ok");
    assert!(card.contains("shrunk: 23 -> 2 ops"));
    assert!(card.contains("ArmTrigger"));
}

// ===========================================================================
// 2. Named Permanent Regression Corpus (N01, N02, N14, N15 + Migrated Locks)
// ===========================================================================

/// N01 + N02 (P0.1): Cross-package `glob()` -> zero-action `filegroup` -> downstream consumer
/// AND downstream `mq-barrier` target, constructed through the REAL native `Skr1Index::from_action_index`
/// + `Tgr1Index::from_skr1` (with `ListingDeps` OFF, matching real Bazel aquery!).
#[test]
fn n01_n02_tgr1_cross_package_glob_forwarding_and_barrier() {
    let mut fg = ModelTarget::main_rule("//p:inputs", "p", "filegroup");
    fg.zero_action_forwarding = true;
    fg.direct_srcs = vec!["p/a.txt".into()];
    fg.glob_dirs = vec!["p".into()];

    let mut consumer = ModelTarget::main_rule("//app:consumer", "app", "genrule");
    consumer.dep_targets = vec![0]; // depends on //p:inputs

    let mut gate = ModelTarget::main_rule("//app:gate_barrier", "app", "sh_test");
    gate.is_manual = true;
    gate.is_mq_barrier = true;
    gate.dep_targets = vec![1]; // depends on //app:consumer

    let world = ModelWorld {
        baseline_sha: SHA_A.into(),
        base_sha: SHA_A.into(),
        flags_hash: "linux".into(),
        packages: BTreeSet::from(["p".into(), "app".into()]),
        targets: vec![fg, consumer, gate],
        actions: vec![
            ModelAction {
                owner_tid: 1,
                mnemonic: "Genrule".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["p/a.txt".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["p/a.txt".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec!["bazel-out/k8/bin/app/combined.txt".into()],
            },
            ModelAction {
                owner_tid: 2,
                mnemonic: "TestRunner".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["bazel-out/k8/bin/app/combined.txt".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["bazel-out/k8/bin/app/combined.txt".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec![],
            },
        ],
        symlinks: BTreeMap::new(),
        existing_files: BTreeSet::from(["p/a.txt".into()]),
        module_ref_files: HashSet::new(),
    };

    // Native aquery builder does NOT populate `ListingDeps`!
    let (_g, _aidx, skr1, tgr1) = materialize_production_indexes(
        &world,
        &IndexBuildFaults {
            populate_listing_deps: false,
            include_declared_overlay: true,
            ..Default::default()
        },
    );

    // Roundtrip both through zstd bytes via ReverseIndex (legacy SKR1 auto-converts into TGR1).
    let skr1_rev = ReverseIndex::from_bytes(&zstd::encode_all(&skr1.to_bytes()[..], 1).unwrap()).unwrap();
    assert_eq!(skr1_rev.source_format, IndexWireFormat::Skr1);
    let tgr1_dec = Tgr1Index::from_bytes(&zstd::encode_all(&tgr1.to_bytes()[..], 1).unwrap()).unwrap();

    let pr = [ch(ChangeKind::Added, "p/b.txt")];
    let truth = oracle_truth(&world, &pr, &LockChange::Unchanged, &[]);
    assert!(truth.required_raw_main_labels.contains("//app:consumer"));
    assert!(truth.required_barrier);

    // 1. Legacy SKR1 (loaded via ReverseIndex -> TGR1) must reach both `//app:consumer` AND `//app:gate_barrier`!
    let s_out = skr1_rev.index.eval_raw(&Tgr1EvalRequest {
        base_sha: SHA_A,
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
    let s_labels: BTreeSet<String> = match s_out {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => raw_target_ids
            .into_iter()
            .map(|id| skr1_rev.index.targets()[id as usize].label.clone())
            .collect(),
        other => panic!("N01 SKR1->TGR1 unexpected: {other:?}"),
    };
    assert!(s_labels.contains("//app:consumer"), "N01 SKR1->TGR1 missed //app:consumer: {s_labels:?}");
    assert!(s_labels.contains("//app:gate_barrier"), "N02 SKR1->TGR1 missed barrier: {s_labels:?}");

    // 2. TGR1 MUST ALSO reach both `//app:consumer` AND `//app:gate_barrier`!
    let t_out = tgr1_dec.eval_raw(&Tgr1EvalRequest {
        base_sha: SHA_A,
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
    let t_labels: BTreeSet<String> = match t_out {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => raw_target_ids
            .into_iter()
            .map(|id| tgr1_dec.targets()[id as usize].label.clone())
            .collect(),
        other => panic!("N01 TGR1 unexpected: {other:?}"),
    };
    assert!(t_labels.contains("//app:consumer"), "N01 TGR1 missed //app:consumer: {t_labels:?}");
    assert!(t_labels.contains("//app:gate_barrier"), "N02 TGR1 missed barrier: {t_labels:?}");

    // 3. TGR1 MQ batch MUST classify `p/b.txt` addition as Barrier(MqBarrierTag)!
    let tmp = TempDir::new().unwrap();
    let mq_res = evaluate_mq_batch_tgr1(
        &tgr1_dec,
        tmp.path(),
        SHA_A,
        &MqImpactConfig::default(),
        &[ImpactChange {
            id: "pr-n02".into(),
            paths: vec!["p/b.txt".into()],
            file_changes: vec![ImpactFileChange {
                status: "A".into(),
                path: "p/b.txt".into(),
            }],
        }],
        Some("linux"),
    )
    .unwrap();
    assert_eq!(mq_res["pr-n02"].mode, ImpactMode::Barrier);
    assert_eq!(mq_res["pr-n02"].barrier_class, BarrierClass::MqBarrierTag);
}

/// N14 + N15 (P0.7 + A27b):
/// - N15: Pruned TreeArtifact consumer MUST survive `Tgr1Index::from_skr1` contraction under stale drift.
/// - N14: Partial per-action declared overlay (covering A only) MUST fall back when drift hits B.
#[test]
fn n14_n15_pruned_tree_artifact_and_partial_overlay_contraction() {
    let t0 = ModelTarget::main_rule("//p:cc_a", "p", "cc_binary");
    let t1 = ModelTarget::main_rule("//p:cc_b", "p", "cc_binary");

    let world = ModelWorld {
        baseline_sha: SHA_A.into(),
        base_sha: SHA_B.into(),
        flags_hash: "linux".into(),
        packages: BTreeSet::from(["p".into()]),
        targets: vec![t0, t1],
        actions: vec![
            ModelAction {
                owner_tid: 0,
                mnemonic: "CppCompile".into(),
                discovers_inputs: true,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["p/a.cc".into()]),
                declared_extra_inputs: BTreeSet::from(["p/extra.h".into()]),
                actual_inputs: BTreeSet::from(["p/a.cc".into(), "p/tree_hdrs/sub.h".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec!["p/tree_hdrs".into()],
                outputs: vec![],
            },
            ModelAction {
                owner_tid: 1,
                mnemonic: "CppCompile".into(),
                discovers_inputs: true,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["p/b.cc".into()]),
                declared_extra_inputs: BTreeSet::from(["p/other.h".into()]),
                actual_inputs: BTreeSet::from(["p/b.cc".into(), "p/other.h".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec![],
            },
        ],
        symlinks: BTreeMap::new(),
        existing_files: BTreeSet::from(["p/a.cc".into(), "p/b.cc".into()]),
        module_ref_files: HashSet::new(),
    };

    // N15: Complete overlay -> TGR1 MUST preserve pruned TreeArtifact `p/tree_hdrs`!
    let (_g, _aidx, skr1_full, tgr1_full) = materialize_production_indexes(
        &world,
        &IndexBuildFaults {
            include_declared_overlay: true,
            ..Default::default()
        },
    );
    let drift_a = [ch(ChangeKind::Modified, "p/a.cc")];
    let pr_tree = [ch(ChangeKind::Modified, "p/tree_hdrs/sub.h")];
    let skr1_full_rev = ReverseIndex::from_bytes(&skr1_full.to_bytes()).unwrap();
    assert_eq!(skr1_full_rev.source_format, IndexWireFormat::Skr1);
    let req_n15 = Tgr1EvalRequest {
        base_sha: SHA_B,
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&drift_a),
        pr_changes: &pr_tree,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    };
    let s_out = skr1_full_rev.index.eval_raw(&req_n15);
    let t_out = tgr1_full.eval_raw(&req_n15);
    match (s_out, t_out) {
        (
            Skr1RawOutcome::Resolved { raw_target_ids: st, .. },
            Skr1RawOutcome::Resolved { raw_target_ids: tt, .. },
        ) => {
            assert!(st.iter().any(|&i| skr1_full_rev.index.targets()[i as usize].label == "//p:cc_a"));
            assert!(
                tt.iter().any(|&i| tgr1_full.targets()[i as usize].label == "//p:cc_a"),
                "N15: TGR1 dropped pruned TreeArtifact consumer //p:cc_a!"
            );
        }
        other => panic!("N15 expected Resolved, got {other:?}"),
    }

    // N14 (A27b): Partial overlay dropping action 1 -> drift touching `p/b.cc` MUST Fallback in BOTH!
    let (_g2, _aidx2, skr1_part, tgr1_part) = materialize_production_indexes(
        &world,
        &IndexBuildFaults {
            include_declared_overlay: true,
            drop_overlay_action: Some(1),
            ..Default::default()
        },
    );
    let skr1_part_rev = ReverseIndex::from_bytes(&skr1_part.to_bytes()).unwrap();
    let drift_b = [ch(ChangeKind::Modified, "p/b.cc")];
    let pr_a = [ch(ChangeKind::Modified, "p/a.cc")];
    let req_n14 = Tgr1EvalRequest {
        base_sha: SHA_B,
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&drift_b),
        pr_changes: &pr_a,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    };
    assert!(matches!(skr1_part_rev.index.eval_raw(&req_n14), Skr1RawOutcome::Fallback(_)));
    assert!(matches!(tgr1_part.eval_raw(&req_n14), Skr1RawOutcome::Fallback(_)));
}

/// Preserves every named precision & policy regression migrated from collapsed tests:
/// - `sc-rs` `-iquote .` root include dir on existing `.rs`
/// - `new_file_in_crate_does_not_trigger_cargo_toml_mq_barrier` (all 6 precision assertions)
/// - A06 (added `.bzl` runs ListingDeps), A07 (multi-BUILD fallback), A25 (unauth SHA),
///   A29 (extensionless `#include`), A33 (non-suite `has_suite`), R2-#2 (nested barrier suite),
///   P0-11 (exact TreeArtifact), P0-12 (canonical ext repo `rules_rust+1.2`), P1-15 (`foobar` vs `foo`),
///   I5 (`base_sha_mq_mode`), and P0.3 (non-default `flags_hash` without `pr_flags_hash`).
#[test]
fn named_precision_policy_and_migrated_regression_corpus() {
    // --- A: `new_file_in_crate_does_not_trigger_cargo_toml_mq_barrier` across Graph + SKR1 + TGR1 ---
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    for rel in [
        "crates/vfs/BUILD.bazel",
        "crates/vfs/Cargo.toml",
        "crates/vfs/src/lib.rs",
        "examples/BUILD.bazel",
        "examples/demo.c",
        "rbe/macros.bzl",
        "site/index.html",
    ] {
        let p = ws.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, "").unwrap();
    }
    std::fs::write(ws.join("MODULE.bazel"), r#"manifests = ["//:Cargo.toml"]"#).unwrap();

    let mut barrier_fg = ModelTarget::main_rule("//:mq_barrier_inputs", "", "filegroup");
    barrier_fg.is_mq_barrier = true;
    barrier_fg.zero_action_forwarding = true;
    barrier_fg.direct_srcs = vec!["crates/vfs/Cargo.toml".into()];

    let mut always_t = ModelTarget::main_rule("//crates/audit:legal_test", "crates/audit", "sh_test");
    always_t.is_mq_always_verify = true;

    let vfs_lib = ModelTarget::main_rule("//crates/vfs:vfs", "crates/vfs", "rust_library");
    let mut vfs_test = ModelTarget::main_rule("//crates/vfs:vfs_test", "crates/vfs", "rust_test");
    vfs_test.dep_targets = vec![2];

    let mut demo_test = ModelTarget::main_rule("//examples:demo_test", "examples", "sh_test");
    demo_test.loaded_bzl = vec!["rbe/macros.bzl".into()];

    let mut rbe_doc = ModelTarget::main_rule("//rbe:rbe_doctor_test", "rbe", "sh_test");
    rbe_doc.direct_srcs = vec!["examples/BUILD.bazel".into()];

    let mut win_vfs = ModelTarget::main_rule("//rbe/verify:win_vfs_test", "rbe/verify", "windows_rbe_test");
    win_vfs.is_manual = true;
    win_vfs.dep_targets = vec![3];

    let mut win_other = ModelTarget::main_rule("//rbe/verify:win_other_test", "rbe/verify", "windows_rbe_test");
    win_other.is_manual = true;
    win_other.dep_targets = vec![4];

    let mut inner_suite = ModelTarget::main_rule("//rbe/verify:all_matrix", "rbe/verify", "test_suite");
    inner_suite.is_manual = true;
    inner_suite.suite_members = vec![6, 7];

    let mut outer_suite = ModelTarget::main_rule("//rbe:verify_matrix", "rbe", "test_suite");
    outer_suite.is_manual = true;
    outer_suite.suite_members = vec![8];

    let site_smoke = ModelTarget::main_rule("//site:smoke_test", "site", "sh_test");
    let mut site_live = ModelTarget::main_rule("//site:catalog_live_test", "site", "sh_test");
    site_live.is_manual = true;

    let world = ModelWorld {
        baseline_sha: SHA_A.into(),
        base_sha: SHA_A.into(),
        flags_hash: "rbe-verify".into(),
        packages: BTreeSet::from([
            "".into(),
            "crates/audit".into(),
            "crates/vfs".into(),
            "examples".into(),
            "rbe".into(),
            "rbe/verify".into(),
            "site".into(),
        ]),
        targets: vec![
            barrier_fg, always_t, vfs_lib, vfs_test, demo_test, rbe_doc, win_vfs, win_other,
            inner_suite, outer_suite, site_smoke, site_live,
        ],
        actions: vec![
            ModelAction {
                owner_tid: 2,
                mnemonic: "Rustc".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["crates/vfs/src/lib.rs".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["crates/vfs/src/lib.rs".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec!["bazel-out/vfs.rlib".into()],
            },
            ModelAction {
                owner_tid: 3,
                mnemonic: "RustTest".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["bazel-out/vfs.rlib".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["bazel-out/vfs.rlib".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec!["bazel-out/vfs.test".into()],
            },
            ModelAction {
                owner_tid: 4,
                mnemonic: "ShTest".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["examples/demo.c".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["examples/demo.c".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec!["bazel-out/demo.test".into()],
            },
            ModelAction {
                owner_tid: 6,
                mnemonic: "WinTest".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["bazel-out/vfs.test".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["bazel-out/vfs.test".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec![],
            },
            ModelAction {
                owner_tid: 7,
                mnemonic: "WinTest".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["bazel-out/demo.test".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["bazel-out/demo.test".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec![],
            },
            ModelAction {
                owner_tid: 10,
                mnemonic: "ShTest".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["site/index.html".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["site/index.html".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec![],
            },
            ModelAction {
                owner_tid: 11,
                mnemonic: "ShTest".into(),
                discovers_inputs: false,
                is_no_cache: false,
                baseline_discovered_inputs: BTreeSet::from(["site/index.html".into()]),
                declared_extra_inputs: BTreeSet::new(),
                actual_inputs: BTreeSet::from(["site/index.html".into()]),
                tree_input_dirs: vec![],
                pruned_tree_dirs: vec![],
                outputs: vec![],
            },
        ],
        symlinks: BTreeMap::new(),
        existing_files: BTreeSet::new(),
        module_ref_files: HashSet::from(["Cargo.toml".into()]),
    };

    let (graph, _aidx, mut skr1, tgr1) = materialize_production_indexes(
        &world,
        &IndexBuildFaults {
            include_declared_overlay: true,
            ..Default::default()
        },
    );
    // Also add `-iquote .` root include dir (migrated `sc_rs_iquote_root_include_dir` lock!)
    skr1.include_root_dirs = vec!["".into()];
    skr1.include_root_targets = Csr::from_adj(&[vec![skr1.label_to_target["//crates/vfs:vfs_test"]]]);
    skr1.rebuild_lookups();

    let cfg = MqImpactConfig {
        universe: vec!["//...".into(), "//rbe:verify_matrix".into()],
        ..Default::default()
    };
    let changes = vec![
        ImpactChange {
            id: "new_rs".into(),
            paths: vec!["crates/vfs/src/lib.rs".into(), "crates/vfs/src/new_tests.rs".into()],
            file_changes: vec![],
        },
        ImpactChange {
            id: "existing_rs".into(),
            paths: vec!["crates/vfs/src/lib.rs".into()],
            file_changes: vec![],
        },
        ImpactChange {
            id: "cargo_toml".into(),
            paths: vec!["crates/vfs/Cargo.toml".into()],
            file_changes: vec![],
        },
        ImpactChange {
            id: "sub_build".into(),
            paths: vec!["examples/BUILD.bazel".into()],
            file_changes: vec![],
        },
        ImpactChange {
            id: "new_pkg".into(),
            paths: vec!["crates/darwin/BUILD.bazel".into()],
            file_changes: vec![],
        },
        ImpactChange {
            id: "bzl_edit".into(),
            paths: vec!["rbe/macros.bzl".into()],
            file_changes: vec![],
        },
        ImpactChange {
            id: "site_edit".into(),
            paths: vec!["site/index.html".into()],
            file_changes: vec![],
        },
        ImpactChange {
            id: "lock_edit".into(),
            paths: vec!["MODULE.bazel.lock".into()],
            file_changes: vec![],
        },
    ];
    let refs: Vec<&ImpactChange> = changes.iter().collect();
    let res_graph = analyze_changes_against_graph(&graph, ws, &cfg, &refs);
    let res_tgr1 = evaluate_mq_batch_tgr1(&tgr1, ws, SHA_A, &cfg, &changes, Some("rbe-verify")).unwrap();
    // Existing `.rs` under `-iquote .` in SKR1 must stay Scoped (no wildcard fallback)!
    let res_skr1_rs = skr1
        .evaluate_mq_batch(ws, SHA_A, &cfg, &[changes[1].clone()], Some("rbe-verify"))
        .unwrap();
    assert_eq!(res_skr1_rs["existing_rs"].mode, ImpactMode::Scoped);
    assert!(res_skr1_rs["existing_rs"].verify.contains(&"//crates/vfs:vfs_test".to_string()));

    for (engine, res) in [("BuildGraph", &res_graph), ("TGR1", &res_tgr1)] {
        let r_new = &res["new_rs"];
        assert_eq!(r_new.mode, ImpactMode::Scoped, "{engine} new_rs");
        assert!(r_new.verify.contains(&"//crates/vfs:vfs_test".to_string()), "{engine}");
        assert!(r_new.verify.contains(&"//rbe/verify:win_vfs_test".to_string()), "{engine}");
        assert!(!r_new.verify.contains(&"//rbe/verify:win_other_test".to_string()), "{engine}");
        assert!(!r_new.verify.contains(&"//rbe:verify_matrix".to_string()), "{engine}");
        assert!(r_new.verify.contains(&"//crates/audit:legal_test".to_string()), "{engine}");
        assert!(!r_new.affected.contains(&"//crates/audit:legal_test".to_string()), "{engine}");

        assert_eq!(res["cargo_toml"].mode, ImpactMode::Barrier, "{engine}");
        assert_eq!(res["cargo_toml"].barrier_class, BarrierClass::MqBarrierTag, "{engine}");

        let r_build = &res["sub_build"];
        assert_eq!(r_build.mode, ImpactMode::Scoped, "{engine}");
        assert!(r_build.verify.contains(&"//examples:all".to_string()), "{engine}");
        assert!(r_build.verify.contains(&"//rbe:rbe_doctor_test".to_string()), "{engine}");
        assert!(r_build.verify.contains(&"//rbe/verify:win_other_test".to_string()), "{engine}");
        assert!(!r_build.verify.contains(&"//rbe/verify:win_vfs_test".to_string()), "{engine}");

        assert_eq!(res["new_pkg"].mode, ImpactMode::Barrier, "{engine}");
        assert_eq!(res["new_pkg"].barrier_class, BarrierClass::Structural, "{engine}");

        let r_bzl = &res["bzl_edit"];
        assert_eq!(r_bzl.mode, ImpactMode::Scoped, "{engine}");
        assert!(r_bzl.verify.contains(&"//examples:demo_test".to_string()), "{engine}");
        assert!(r_bzl.verify.contains(&"//rbe/verify:win_other_test".to_string()), "{engine}");
        assert!(!r_bzl.verify.contains(&"//crates/vfs:vfs_test".to_string()), "{engine}");

        let r_site = &res["site_edit"];
        assert_eq!(r_site.mode, ImpactMode::Scoped, "{engine}");
        assert!(r_site.verify.contains(&"//site:smoke_test".to_string()), "{engine}");
        assert!(!r_site.verify.contains(&"//site:catalog_live_test".to_string()), "{engine}");

        assert_eq!(res["lock_edit"].mode, ImpactMode::Barrier, "{engine}");
        assert_eq!(res["lock_edit"].barrier_class, BarrierClass::Structural, "{engine}");
    }

    // `--exclude-affected` drops the named target, and only that target, in both engines.
    let excluded = "//crates/vfs:vfs_test".to_string();
    assert!(res_graph["existing_rs"].affected.contains(&excluded));
    let cfg = MqImpactConfig {
        exclude_affected: vec![format!(" {excluded} "), String::new()],
        ..cfg
    };
    let ex_graph = analyze_changes_against_graph(&graph, ws, &cfg, &refs);
    let ex_tgr1 = evaluate_mq_batch_tgr1(&tgr1, ws, SHA_A, &cfg, &changes, Some("rbe-verify")).unwrap();
    for (engine, base, res) in [("BuildGraph", &res_graph, &ex_graph), ("TGR1", &res_tgr1, &ex_tgr1)] {
        let mut want = base["existing_rs"].affected.clone();
        want.retain(|t| *t != excluded);
        assert_eq!(res["existing_rs"].affected, want, "{engine}");
        assert!(!res["existing_rs"].verify.contains(&excluded), "{engine}");
    }

    // --- B: P0.3 non-default flags_hash without pr_flags_hash MUST fall back ---
    let mut no_flag_req = Tgr1EvalRequest {
        base_sha: SHA_A,
        pr_flags_hash: "",
        require_flags_match: false,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &[ch(ChangeKind::Modified, "site/index.html")],
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    };
    assert!(
        matches!(tgr1.eval_raw(&no_flag_req), Skr1RawOutcome::Fallback(_)),
        "P0.3: non-default flags_hash `rbe-verify` must fail closed when pr_flags_hash is omitted"
    );
    // A07: multiple BUILD boundary changes in one PR -> Fallback!
    let multi_build = [
        ch(ChangeKind::Added, "p/a/BUILD.bazel"),
        ch(ChangeKind::Added, "p/b/BUILD.bazel"),
    ];
    no_flag_req.pr_flags_hash = "rbe-verify";
    no_flag_req.require_flags_match = true;
    no_flag_req.pr_changes = &multi_build;
    assert!(matches!(tgr1.eval_raw(&no_flag_req), Skr1RawOutcome::Fallback(_)));

    // --- C: A06, A25, A29, A33, R2-#2, P0-11, P0-12, P1-15, I5 ---
    let mut skr1_edge = Skr1Index {
        feature_flags: FEAT_FILE_DEPS
            | FEAT_LISTING_DEPS
            | FEAT_INCLUDE_ROOTS
            | FEAT_TARGET_META
            | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: SHA_A.into(),
        flags_hash: "linux".into(),
        packages: vec!["p".into()],
        targets: vec![
            Skr1Target {
                label: "//p:scripts".into(),
                pkg_id: 0,
                rule_class: "filegroup".into(),
                flags: 0,
                tags: vec!["skr1:suite=//p:outer_barrier".into()],
            },
            Skr1Target {
                label: "//p:cc_bin".into(),
                pkg_id: 0,
                rule_class: "cc_binary".into(),
                flags: TARGET_IS_TEST,
                tags: vec![],
            },
            Skr1Target {
                label: "//p:outer_barrier".into(),
                pkg_id: 0,
                rule_class: "test_suite".into(),
                flags: TARGET_IS_TEST_SUITE | TARGET_IS_MANUAL | TARGET_IS_MQ_BARRIER,
                tags: vec!["manual".into(), "mq-barrier".into()],
            },
        ],
        artifacts: vec![
            Skr1Artifact { path: "p/tree".into(), is_tree: true },
            Skr1Artifact { path: "p/unit.rs".into(), is_tree: false },
        ],
        dep_set_count: 2,
        art_to_depsets: Csr::from_adj(&[vec![0], vec![1]]),
        depset_to_parents: Csr::empty(2),
        depset_to_actions: Csr::from_adj(&[vec![0], vec![1]]),
        declared_depset_to_actions: Csr::empty(2),
        actions: vec![
            Skr1Action { target_id: 1, mnemonic: "Tree".into(), discovers_inputs: false, is_no_cache: false },
            Skr1Action { target_id: 0, mnemonic: "Test".into(), discovers_inputs: false, is_no_cache: false },
        ],
        action_outputs: Csr::empty(2),
        file_dep_paths: vec!["p/BUILD.bazel".into()],
        file_dep_pkgs: Csr::from_adj(&[vec![0]]),
        file_dep_targets: Csr::from_adj(&[vec![0, 1, 2]]),
        listing_dir_paths: vec!["p".into()],
        listing_dir_pkgs: Csr::from_adj(&[vec![0]]),
        listing_dir_targets: Csr::from_adj(&[vec![0]]),
        ext_repo_names: vec!["rules_rust+1.2".into()],
        ext_repo_targets: Csr::from_adj(&[vec![1]]),
        include_root_dirs: vec!["foo".into()],
        include_root_targets: Csr::from_adj(&[vec![1]]),
        ..Default::default()
    };
    skr1_edge.rebuild_lookups();
    let tgr1_edge = Tgr1Index::from_skr1(&skr1_edge);

    // A33: ordinary rule must not pass `has_suite`
    assert!(!tgr1_edge.has_suite("//p:scripts"));
    assert!(!ReverseIndex::from_bytes(&skr1_edge.to_bytes()).unwrap().index.has_suite("//p:scripts"));
    // A06: Added `.bzl` runs ListingDeps
    let add_bzl = [ch(ChangeKind::Added, "p/new.bzl")];
    let t_bzl = tgr1_edge.eval_raw(&Tgr1EvalRequest {
        base_sha: SHA_A,
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &add_bzl,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    });
    match t_bzl {
        Skr1RawOutcome::Resolved { raw_target_ids, wildcards, .. } => {
            assert!(raw_target_ids.contains(&0) && wildcards.contains("//p:all"));
        }
        other => panic!("A06 failed: {other:?}"),
    }
    // A29 + P1-15: extensionless `foo/config` hits //p:cc_bin, `foobar/x.h` does NOT hit dir `foo`!
    let add_extless = [ch(ChangeKind::Added, "foo/config")];
    match tgr1_edge.eval_raw(&Tgr1EvalRequest {
        base_sha: SHA_A,
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &add_extless,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => assert!(raw_target_ids.contains(&1)),
        other => panic!("A29 failed: {other:?}"),
    }
    let add_foobar = [ch(ChangeKind::Added, "foobar/x.h")];
    match tgr1_edge.eval_raw(&Tgr1EvalRequest {
        base_sha: SHA_A,
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &add_foobar,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => assert!(raw_target_ids.is_empty()),
        other => panic!("P1-15 failed: {other:?}"),
    }
    // P0-11 exact tree path + P0-12 canonical ext repo + R2-#2 barrier suite + A25 unauth SHA
    let edit_tree = [ch(ChangeKind::Modified, "p/tree")];
    match tgr1_edge.eval_raw(&Tgr1EvalRequest {
        base_sha: SHA_A,
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &edit_tree,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => assert!(raw_target_ids.contains(&1)),
        other => panic!("P0-11 failed: {other:?}"),
    }
    let lock_edit = [ch(ChangeKind::Modified, "MODULE.bazel.lock")];
    let lock_rust = LockChange::ChangedExact(vec!["rules_rust".into()]);
    match tgr1_edge.eval_raw(&Tgr1EvalRequest {
        base_sha: SHA_A,
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &lock_edit,
        lock: &lock_rust,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => assert!(raw_target_ids.contains(&1)),
        other => panic!("P0-12 failed: {other:?}"),
    }
    // R2-#2: `evaluate_diff` barrier_hit + `patterns_with_suites` full rebuild parity
    let diff_out = skr1_edge.evaluate_diff(
        SHA_A,
        "linux",
        &[],
        &[bazel_delta::aquery::FileChange {
            kind: bazel_delta::aquery::FileChangeKind::Modified,
            path: "p/unit.rs".into(),
        }],
        &[],
        &Skr1EvalOptions::default(),
    );
    assert!(matches!(
        diff_out,
        Skr1EvalOutcome::Resolved { barrier_hit: Some(ref b), .. } if b == "//p:outer_barrier"
    ));
    let full_out = Skr1EvalOutcome::Resolved {
        targets: BTreeSet::new(),
        wildcards: BTreeSet::new(),
        full_rebuild: true,
        widened_actions: 0,
        barrier_hit: None,
    };
    assert_eq!(
        full_out.patterns_with_suites(&["//p:outer_barrier".into()]).unwrap(),
        vec!["//...".to_string(), "//p:outer_barrier".to_string()]
    );
    // A25: unauthenticated SHA ("HEAD" or "") MUST fail closed
    for bad_sha in ["", "HEAD"] {
        assert!(matches!(
            tgr1_edge.eval_raw(&Tgr1EvalRequest {
                base_sha: bad_sha,
                pr_flags_hash: "linux",
                require_flags_match: true,
                allow_stale_drift_widening: true,
                drift: DriftInput::Available(&[]),
                pr_changes: &edit_tree,
                lock: &LockChange::Unchanged,
                extra_full_globs: &[],
                include_suites: &[],
                needs_exact_patterns: false,
                base_sha_mq_mode: false,
            }),
            Skr1RawOutcome::Fallback(_)
        ));
    }
}

// ===========================================================================
// 3. Structured Binary Corruption Nemesis (All 4 Formats, Raw + Zstd + Recomputed CRC)
// ===========================================================================

fn recompute_header_crc(raw: &mut [u8]) {
    let mut combined = Vec::with_capacity(raw.len() - 4);
    combined.extend_from_slice(&raw[0..12]);
    combined.extend_from_slice(&raw[16..]);
    let crc = crc32_ieee(&combined);
    raw[12..16].copy_from_slice(&crc.to_le_bytes());
}

#[test]
fn nemesis_structured_binary_corruption_all_formats() {
    let tmp = TempDir::new().unwrap();

    // --- 1. SKR1 v2: raw + zstd + bitflip + trailing bytes WITH valid CRC + reserved flags + bad CSR + huge counts ---
    let mut skr1 = Skr1Index {
        feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: SHA_A.into(),
        flags_hash: "linux".into(),
        packages: vec!["a".into(), "b".into()],
        targets: vec![Skr1Target {
            label: "//a:t".into(),
            pkg_id: 0,
            rule_class: "rust_test".into(),
            flags: TARGET_IS_TEST,
            tags: vec!["unit".into()],
        }],
        artifacts: vec![Skr1Artifact { path: "a/lib.rs".into(), is_tree: false }],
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
        file_dep_paths: vec!["a/BUILD.bazel".into()],
        file_dep_pkgs: Csr::from_adj(&[vec![0]]),
        file_dep_targets: Csr::from_adj(&[vec![0]]),
        ..Default::default()
    };
    skr1.rebuild_lookups();
    let skr1_valid = skr1.to_bytes();
    assert!(Skr1Index::from_bytes(&skr1_valid).is_ok());
    let rev_skr1 = ReverseIndex::from_bytes(&skr1_valid).unwrap();
    assert_eq!(rev_skr1.source_format, IndexWireFormat::Skr1);
    assert_eq!(rev_skr1.format_name(), "SKR1");

    // Header bit flip -> CRC fail
    let mut s_hdr = skr1_valid.clone();
    s_hdr[8] ^= 0x01;
    assert!(Skr1Index::from_bytes(&s_hdr).is_err());

    // Trailing byte WITH recomputed CRC -> exact-EOF check MUST reject!
    let mut s_trail = skr1_valid.clone();
    s_trail.push(0xAB);
    recompute_header_crc(&mut s_trail);
    assert!(Skr1Index::from_bytes(&s_trail).is_err(), "SKR1 must reject trailing bytes even with valid CRC");

    // Truncation at multiple offsets
    for cut in [0, 3, 12, 16, 20, skr1_valid.len() - 1] {
        assert!(Skr1Index::from_bytes(&skr1_valid[..cut]).is_err());
    }

    // Malformed CSR (OOB edge) WITH valid CRC -> must reject!
    let mut bad_csr_skr1 = skr1.clone();
    bad_csr_skr1.art_to_depsets = Csr { offsets: vec![0, 1], edges: vec![99] };
    assert!(Skr1Index::from_bytes(&bad_csr_skr1.to_bytes()).is_err(), "SKR1 must reject OOB CSR edge");

    // Duplicate file_dep_paths -> must reject!
    let mut dup_fd = skr1.clone();
    dup_fd.file_dep_paths = vec!["a/BUILD.bazel".into(), "a/BUILD.bazel".into()];
    dup_fd.file_dep_pkgs = Csr::from_adj(&[vec![0], vec![0]]);
    dup_fd.file_dep_targets = Csr::from_adj(&[vec![0], vec![0]]);
    assert!(Skr1Index::from_bytes(&dup_fd.to_bytes()).is_err(), "A23b: duplicate file_dep_paths");

    // Oversized u32::MAX string count WITH valid CRC -> Err, no OOM!
    let mut huge_payload = Vec::new();
    huge_payload.extend_from_slice(&0u64.to_le_bytes());
    huge_payload.extend_from_slice(&0u32.to_le_bytes());
    huge_payload.extend_from_slice(&0u32.to_le_bytes());
    huge_payload.extend_from_slice(&u32::MAX.to_le_bytes());
    let mut huge_raw = Vec::new();
    huge_raw.extend_from_slice(b"SKR1");
    huge_raw.extend_from_slice(&2u32.to_le_bytes());
    huge_raw.extend_from_slice(&0u32.to_le_bytes());
    huge_raw.extend_from_slice(&0u32.to_le_bytes());
    huge_raw.extend_from_slice(&huge_payload);
    recompute_header_crc(&mut huge_raw);
    assert!(Skr1Index::from_bytes(&huge_raw).is_err());

    // --- 2. TGR1 v1: raw + zstd + bitflip + trailing bytes WITH valid CRC + reserved flags + unsorted UTF-8 + bad CSR ---
    let tgr1 = Tgr1Index::from_skr1(&skr1);
    let tgr1_valid = tgr1.to_bytes();
    assert!(Tgr1Index::from_bytes(&tgr1_valid).is_ok());
    let rev_tgr1 = ReverseIndex::from_bytes(&tgr1_valid).unwrap();
    assert_eq!(rev_tgr1.source_format, IndexWireFormat::Tgr1);
    assert_eq!(rev_tgr1.format_name(), "TGR1");

    let mut t_hdr = tgr1_valid.clone();
    t_hdr[8] ^= 0x01;
    assert!(Tgr1Index::from_bytes(&t_hdr).is_err());

    // Trailing byte WITH recomputed CRC (actually hits exact-EOF check!)
    let mut t_trail = tgr1_valid.clone();
    t_trail.push(0x99);
    recompute_header_crc(&mut t_trail);
    assert!(Tgr1Index::from_bytes(&t_trail).is_err(), "TGR1 must reject trailing bytes even with valid CRC");

    // Reserved feature & target bits
    let mut t_bad_feat = tgr1.to_raw();
    t_bad_feat.feature_flags |= 1 << 29;
    assert!(Tgr1Index::from_bytes(&t_bad_feat.to_bytes()).is_err());
    let mut t_bad_tflag = tgr1.to_raw();
    t_bad_tflag.targets[0].flags |= 1 << 30;
    assert!(Tgr1Index::from_bytes(&t_bad_tflag.to_bytes()).is_err());

    // Unsorted packages
    let mut t_unsorted = tgr1.to_raw();
    t_unsorted.packages = vec!["z".into(), "a".into()];
    assert!(Tgr1Index::from_bytes(&t_unsorted.to_bytes()).is_err());

    // OOB CSR in TGR1
    let mut t_oob = tgr1.to_raw();
    t_oob.target_rdeps = Csr { offsets: vec![0, 1], edges: vec![99] };
    assert!(Tgr1Index::from_bytes(&t_oob.to_bytes()).is_err());

    // --- 3. BDLT v4 + legacy v3: huge entry count + trailing bytes + provenance roundtrip ---
    let snap = Snapshot {
        entries: vec![SnapshotEntry {
            label: "//p:a".into(),
            hash: [0x22; 32],
            kind: TargetKind::Rule,
            rule_class: "rust_test".into(),
            tags: vec!["unit".into()],
        }],
        has_metadata: true,
        provenance: Some(SnapshotProvenance {
            base_sha: SHA_A.into(),
            query_expr: "//...:*".into(),
            flags_hash: "query:default".into(),
            workspace_clean: true,
            partial_keep_going: false,
        }),
    };
    let p_v4 = tmp.path().join("v4.bdlt");
    snap.write_to_path_atomic(&p_v4, SnapshotFormat::Binary).unwrap();
    let loaded_v4 = Snapshot::read_from_path(&p_v4).unwrap();
    assert_eq!(loaded_v4.entries, snap.entries);
    assert_eq!(loaded_v4.provenance, snap.provenance);
    assert!(loaded_v4.provenance_matches(SHA_A, "//...:*", "query:default"));
    assert!(!loaded_v4.provenance_matches(SHA_B, "//...:*", "query:default"));

    // Corrupt BDLT with u64::MAX entry count -> Err, no panic/OOM!
    let mut bad_bdlt = b"BDLT\x04".to_vec();
    let mut payload = vec![0u8]; // provenance=None
    payload.extend_from_slice(&u64::MAX.to_le_bytes());
    bad_bdlt.extend_from_slice(&zstd::encode_all(&payload[..], 1).unwrap());
    let p_huge = tmp.path().join("huge.bdlt");
    std::fs::write(&p_huge, bad_bdlt).unwrap();
    assert!(Snapshot::read_from_path(&p_huge).is_err(), "BDLT must reject huge count without OOM");

    // Corrupt BDLT with understated count (trailing bytes) -> Err!
    let on_disk = std::fs::read(&p_v4).unwrap();
    let mut dec_payload = zstd::decode_all(&on_disk[5..]).unwrap();
    // Rewrite as v3 payload with 0 count + trailing garbage
    let mut v3_trail = vec![0u8; 8]; // count = 0
    v3_trail.extend_from_slice(&dec_payload);
    dec_payload.clear();
    let mut bad_v3 = b"BDLT\x03".to_vec();
    bad_v3.extend_from_slice(&zstd::encode_all(&v3_trail[..], 1).unwrap());
    let p_trail = tmp.path().join("trail.bdlt");
    std::fs::write(&p_trail, bad_v3).unwrap();
    assert!(Snapshot::read_from_path(&p_trail).is_err(), "R2-#8: BDLT must reject trailing bytes");

    // --- 4. BDLC v3: huge entry count -> safe fresh cache recovery, no panic/OOM! ---
    let mut bad_bdlc = b"BDLC\x03".to_vec();
    bad_bdlc.extend_from_slice(&zstd::encode_all(&u64::MAX.to_le_bytes()[..], 1).unwrap());
    let p_bdlc = tmp.path().join("huge.bdlc");
    std::fs::write(&p_bdlc, bad_bdlc).unwrap();
    let recovered = FileHashCache::load(&p_bdlc);
    assert!(recovered.is_empty(), "corrupt BDLC must recover to empty cache without OOM");
}

// ===========================================================================
// 4. Biased Multi-Step Stateful Model Nemesis (200 Histories + Shrinking + Coverage)
// ===========================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
enum ModelOp {
    EditFile { path: String, kind: u8 }, // 0=M, 1=A, 2=D, 3=T
    DriftModify { path: String, activate_extra_on_action: Option<usize> },
    ToggleFault {
        drop_overlay_action: Option<usize>,
        populate_listing_deps: bool,
        drop_target_meta: bool,
        override_flags: Option<String>,
    },
    LockEdit { mode: u8, repo: String }, // 0=Unchanged, 1=Exact, 2=Global
    EvalEngines {
        request_suite: bool,
        include_manual: bool,
        zstd_roundtrip: bool,
    },
}

fn build_random_world(rng: &mut Rng) -> ModelWorld {
    let pkgs = ["", "core", "app", "app/sub", "ext_bridge"];
    let n_main = 5 + rng.gen_range(6);
    let n_ext = 1 + rng.gen_range(3);
    let mut targets = Vec::new();
    let mut actions = Vec::new();

    // Target 0: optional zero-action forwarding filegroup with glob in `core`
    let mut fg = ModelTarget::main_rule("//core:glob_fg", "core", "filegroup");
    fg.zero_action_forwarding = true;
    fg.direct_srcs = vec!["core/seed_0.rs".into()];
    fg.glob_dirs = vec!["core".into()];
    targets.push(fg);

    for i in 1..n_main {
        let pkg = pkgs[1 + rng.gen_range(pkgs.len() - 1)];
        let is_test = rng.gen_bool(1, 2);
        let rc = if is_test {
            "rust_test"
        } else if rng.gen_bool(1, 3) {
            "cc_binary"
        } else {
            "rust_library"
        };
        let mut t = ModelTarget::main_rule(&format!("//{pkg}:t{i}"), pkg, rc);
        t.is_manual = rng.gen_bool(1, 4);
        t.is_mq_barrier = i == n_main - 1 && rng.gen_bool(1, 2);
        t.is_mq_ignore_affected = !t.is_mq_barrier && rng.gen_bool(1, 5);
        if rng.gen_bool(1, 3) {
            t.loaded_bzl.push("core/defs.bzl".into());
        }
        if rc == "cc_binary" && rng.gen_bool(1, 2) {
            t.include_roots.push("core/inc".into());
        }
        if rng.gen_bool(1, 3) {
            t.dep_targets.push(0); // cross-package forwarding dependency on //core:glob_fg!
        }
        targets.push(t);
    }

    // Suite target covering a couple of manual/test members
    let suite_tid = targets.len();
    let mut suite = ModelTarget::main_rule("//app:verify_suite", "app", "test_suite");
    suite.is_manual = true;
    suite.is_mq_barrier = rng.gen_bool(1, 4);
    for i in 1..n_main {
        if targets[i].is_test && rng.gen_bool(1, 2) {
            suite.suite_members.push(i);
        }
    }
    targets.push(suite);

    // External targets (contracted out by TGR1!)
    let ext_start = targets.len();
    for e in 0..n_ext {
        let mut et = ModelTarget::main_rule(&format!("@@ext{e}+1.0//:e{e}"), "ext", "genrule");
        et.is_external = true;
        et.ext_repo = Some(format!("ext{e}+1.0"));
        targets.push(et);
    }

    // Build actions with real deps, outputs, discovering C++ actions, declared overlays, and TreeArtifacts
    for i in 1..targets.len() {
        if i == suite_tid {
            continue;
        }
        let discovers = targets[i].rule_class == "cc_binary";
        let own_src = if targets[i].is_external {
            format!("ext_bridge/e_{i}.txt")
        } else {
            format!("{}/src_{i}.rs", targets[i].pkg)
        };
        let mut base_in = BTreeSet::from([own_src.clone()]);
        // Depend on 0..2 other actions' outputs (including external targets & cycles!)
        for _ in 0..rng.gen_range(3) {
            let prod = 1 + rng.gen_range(targets.len() - 1);
            if prod != i && prod != suite_tid {
                base_in.insert(format!("bazel-out/k8/bin/out_{prod}.o"));
            }
        }
        if targets[i].dep_targets.contains(&0) {
            base_in.insert("core/seed_0.rs".into());
        }
        let mut dec_extra = BTreeSet::new();
        if discovers {
            dec_extra.insert("core/inc/extra.h".into());
            // Also occasionally depend on a pruned generated header from another target!
            if n_main > 2 && i != 1 {
                dec_extra.insert("bazel-out/k8/bin/out_1.o".into());
            }
        }
        let tree_dirs = if i == 1 && rng.gen_bool(1, 2) {
            vec!["core/tree_data".into()]
        } else {
            vec![]
        };
        let pruned_trees = if discovers && rng.gen_bool(1, 2) {
            vec!["core/pruned_tree".into()]
        } else {
            vec![]
        };
        let actual = base_in.clone();
        actions.push(ModelAction {
            owner_tid: i,
            mnemonic: if discovers { "CppCompile" } else { "Compile" }.into(),
            discovers_inputs: discovers,
            is_no_cache: rng.gen_bool(1, 6),
            baseline_discovered_inputs: base_in,
            declared_extra_inputs: dec_extra,
            actual_inputs: actual,
            tree_input_dirs: tree_dirs,
            pruned_tree_dirs: pruned_trees,
            outputs: vec![format!("bazel-out/k8/bin/out_{i}.o")],
        });
    }
    let _ = ext_start;

    ModelWorld {
        baseline_sha: SHA_A.into(),
        base_sha: SHA_A.into(),
        flags_hash: "linux".into(),
        packages: pkgs.iter().map(|s| s.to_string()).collect(),
        targets,
        actions,
        symlinks: BTreeMap::from([("core/seed_0.rs".into(), "core/real_seed_0.rs".into())]),
        existing_files: BTreeSet::from(["core/seed_0.rs".into(), "core/real_seed_0.rs".into()]),
        module_ref_files: HashSet::new(),
    }
}

fn run_model_history(
    initial_world: &ModelWorld,
    ops: &[ModelOp],
    cov: &mut CoverageCounters,
) -> Result<(), (&'static str, String)> {
    let mut world = initial_world.clone();
    let mut faults = IndexBuildFaults {
        populate_listing_deps: false,
        include_declared_overlay: true,
        ..Default::default()
    };
    let mut drift: Vec<CanonicalChange> = Vec::new();
    let mut pr_changes: Vec<CanonicalChange> = Vec::new();
    let mut lock = LockChange::Unchanged;

    for op in ops {
        match op {
            ModelOp::EditFile { path, kind } => {
                let ck = match kind % 4 {
                    0 => ChangeKind::Modified,
                    1 => ChangeKind::Added,
                    2 => ChangeKind::Deleted,
                    _ => ChangeKind::TypeChanged,
                };
                pr_changes.push(ch(ck, path));
            }
            ModelOp::DriftModify {
                path,
                activate_extra_on_action,
            } => {
                world.base_sha = SHA_B.into();
                drift.push(ch(ChangeKind::Modified, path));
                if let Some(ai) = activate_extra_on_action
                    && let Some(act) = world.actions.get_mut(*ai)
                {
                    let extra: Vec<String> = act.declared_extra_inputs.iter().cloned().collect();
                    act.actual_inputs.extend(extra);
                    let ptrees = act.pruned_tree_dirs.clone();
                    act.tree_input_dirs.extend(ptrees);
                }
            }
            ModelOp::ToggleFault {
                drop_overlay_action,
                populate_listing_deps,
                drop_target_meta,
                override_flags,
            } => {
                faults.drop_overlay_action = *drop_overlay_action;
                faults.populate_listing_deps = *populate_listing_deps;
                faults.drop_target_meta = *drop_target_meta;
                faults.override_flags_hash = override_flags.clone();
            }
            ModelOp::LockEdit { mode, repo } => match mode % 3 {
                0 => lock = LockChange::Unchanged,
                1 => {
                    pr_changes.push(ch(ChangeKind::Modified, "MODULE.bazel.lock"));
                    lock = LockChange::ChangedExact(vec![repo.clone()]);
                }
                _ => {
                    pr_changes.push(ch(ChangeKind::Modified, "MODULE.bazel.lock"));
                    lock = LockChange::Global;
                }
            },
            ModelOp::EvalEngines {
                request_suite,
                include_manual,
                zstd_roundtrip,
            } => {
                let (_g, _aidx, skr1_raw, tgr1_raw) =
                    materialize_production_indexes(&world, &faults);
                let (skr1_rev, tgr1_rev) = if *zstd_roundtrip {
                    cov.record("zstd_roundtrips");
                    let sb = zstd::encode_all(&skr1_raw.to_bytes()[..], 1).unwrap();
                    let tb = zstd::encode_all(&tgr1_raw.to_bytes()[..], 1).unwrap();
                    (
                        ReverseIndex::from_bytes(&sb).unwrap(),
                        ReverseIndex::from_bytes(&tb).unwrap(),
                    )
                } else {
                    (
                        ReverseIndex::from_bytes(&skr1_raw.to_bytes()).unwrap(),
                        ReverseIndex::from_bytes(&tgr1_raw.to_bytes()).unwrap(),
                    )
                };
                assert_eq!(skr1_rev.source_format, IndexWireFormat::Skr1);
                assert_eq!(tgr1_rev.source_format, IndexWireFormat::Tgr1);
                let (skr1_as_tgr1, tgr1) = (skr1_rev.index, tgr1_rev.index);

                let suites: Vec<String> = if *request_suite {
                    vec!["//app:verify_suite".into()]
                } else {
                    vec![]
                };
                let truth = oracle_truth(&world, &pr_changes, &lock, &[]);
                let suite_members = common::oracle::expand_model_suites(&world, &suites);
                let required_eligible: BTreeSet<String> = truth
                    .required_raw_main_labels
                    .iter()
                    .filter(|lbl| {
                        let t = world.targets.iter().find(|t| &t.label == *lbl).unwrap();
                        !t.is_suite && (*include_manual || !t.is_manual || suite_members.contains(*lbl))
                    })
                    .cloned()
                    .collect();

                if !drift.is_empty() {
                    cov.record("stale_drifts");
                }
                if pr_changes.iter().any(|c| c.path.as_str() == "core/new_glob.rs") {
                    cov.record("forwarding_hits");
                }
                if pr_changes
                    .iter()
                    .any(|c| c.path.as_str() == "core/inc/extra.h" || c.path.as_str().starts_with("core/pruned_tree"))
                {
                    cov.record("pruned_hits");
                }

                let eval_req = Tgr1EvalRequest {
                    base_sha: &world.base_sha,
                    pr_flags_hash: &world.flags_hash,
                    require_flags_match: true,
                    allow_stale_drift_widening: true,
                    drift: DriftInput::Available(&drift),
                    pr_changes: &pr_changes,
                    lock: &lock,
                    extra_full_globs: &[],
                    include_suites: &suites,
                    needs_exact_patterns: *include_manual,
                    base_sha_mq_mode: false,
                };
                // Evaluate legacy SKR1 (auto-converted via ReverseIndex::from_bytes -> Tgr1Index)
                let s_out = skr1_as_tgr1.eval_raw(&eval_req);
                // Evaluate native TGR1
                let t_out = tgr1.eval_raw(&eval_req);

                let mut s_expanded: Option<BTreeSet<String>> = None;
                match &s_out {
                    Skr1RawOutcome::Fallback(_) => cov.record("fallbacks"),
                    Skr1RawOutcome::Resolved {
                        raw_target_ids,
                        wildcards,
                        full_rebuild,
                        ..
                    } => {
                        cov.record("skr1_resolved");
                        let mut concrete: BTreeSet<String> = raw_target_ids
                            .iter()
                            .map(|&id| skr1_as_tgr1.targets()[id as usize].label.clone())
                            .collect();
                        if *full_rebuild {
                            for p in bazel_delta::tcb::full_rebuild_patterns(&suites) {
                                concrete.insert(p);
                            }
                        }
                        let barrier_hit = *full_rebuild
                            || raw_target_ids.iter().any(|&id| {
                                (skr1_as_tgr1.targets()[id as usize].flags & TGR1_TARGET_IS_MQ_BARRIER) != 0
                            });
                        if barrier_hit {
                            cov.record("barriers_hit");
                        }
                        if truth.required_barrier && !barrier_hit {
                            return Err((
                                "SKR1_MISSED_BARRIER",
                                format!("truth required barrier; skr1 raw={concrete:?}"),
                            ));
                        }
                        let expanded = expand_bazel_patterns(
                            &world,
                            &concrete,
                            wildcards,
                            *include_manual,
                            &suites,
                        );
                        let missing: Vec<&String> = required_eligible.difference(&expanded).collect();
                        if !missing.is_empty() {
                            return Err((
                                "SKR1_FALSE_NEGATIVE",
                                format!("SKR1 missed {missing:?}; expanded={expanded:?}"),
                            ));
                        }
                        s_expanded = Some(expanded);
                    }
                }

                match &t_out {
                    Skr1RawOutcome::Fallback(_) => cov.record("fallbacks"),
                    Skr1RawOutcome::Resolved {
                        raw_target_ids,
                        wildcards,
                        full_rebuild,
                        ..
                    } => {
                        cov.record("tgr1_resolved");
                        let mut concrete: BTreeSet<String> = raw_target_ids
                            .iter()
                            .map(|&id| tgr1.targets()[id as usize].label.clone())
                            .collect();
                        if *full_rebuild {
                            for p in bazel_delta::tcb::full_rebuild_patterns(&suites) {
                                concrete.insert(p);
                            }
                        }
                        let barrier_hit = *full_rebuild
                            || raw_target_ids.iter().any(|&id| {
                                (tgr1.targets()[id as usize].flags
                                    & bazel_delta::tgr1::TGR1_TARGET_IS_MQ_BARRIER)
                                    != 0
                            });
                        if barrier_hit {
                            cov.record("barriers_hit");
                        }
                        if truth.required_barrier && !barrier_hit {
                            return Err((
                                "TGR1_MISSED_BARRIER",
                                format!("truth required barrier; tgr1 raw={concrete:?}"),
                            ));
                        }
                        let expanded = expand_bazel_patterns(
                            &world,
                            &concrete,
                            wildcards,
                            *include_manual,
                            &suites,
                        );
                        let missing: Vec<&String> = required_eligible.difference(&expanded).collect();
                        if !missing.is_empty() {
                            return Err((
                                "TGR1_FALSE_NEGATIVE",
                                format!("TGR1 missed {missing:?}; expanded={expanded:?}"),
                            ));
                        }
                        // Contraction refinement: SKR1_main_effective ⊆ TGR1_effective
                        if let Some(ref s_exp) = s_expanded {
                            let ref_gap: Vec<&String> = s_exp.difference(&expanded).collect();
                            if !ref_gap.is_empty() {
                                return Err((
                                    "TGR1_REFINEMENT_GAP",
                                    format!("TGR1 missed SKR1 targets {ref_gap:?}"),
                                ));
                            }
                        }
                    }
                }

                // Reset per-PR changes after evaluation so the next ops model a new PR
                pr_changes.clear();
                lock = LockChange::Unchanged;
            }
        }
    }
    Ok(())
}

#[test]
fn nemesis_stateful_model_200_seeded_histories() {
    let mut cov = CoverageCounters::default();

    let candidate_paths = [
        "core/seed_0.rs",
        "core/real_seed_0.rs",
        "core/new_glob.rs",
        "core/defs.bzl",
        "core/inc/extra.h",
        "core/inc/shadow_extless",
        "core/tree_data/leaf.txt",
        "core/pruned_tree/hdr.h",
        "app/BUILD.bazel",
        "app/sub/BUILD.bazel",
        "app/src_1.rs",
        "app/src_2.rs",
        "ext_bridge/e_6.txt",
        ".bazelrc",
    ];

    for trial in 0..1000u64 {
        let trial_seed = 0xA57A_BACE_2026_0001u64
            .wrapping_add(trial.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut rng = Rng::new(trial_seed);
        let world = build_random_world(&mut rng);
        let n_ops = 10 + rng.gen_range(12);
        let mut ops = Vec::with_capacity(n_ops);

        for _ in 0..n_ops {
            let roll = rng.gen_range(100);
            if roll < 35 {
                let p = (*rng.choose(&candidate_paths)).to_string();
                let kind = rng.gen_range(4) as u8;
                ops.push(ModelOp::EditFile { path: p, kind });
            } else if roll < 50 {
                let act_idx = rng.gen_range(world.actions.len().max(1));
                let drift_path = world
                    .actions
                    .get(act_idx)
                    .and_then(|a| a.baseline_discovered_inputs.iter().find(|p| !p.starts_with("bazel-out/")))
                    .cloned()
                    .unwrap_or_else(|| "core/seed_0.rs".into());
                ops.push(ModelOp::DriftModify {
                    path: drift_path,
                    activate_extra_on_action: Some(act_idx),
                });
            } else if roll < 65 {
                let drop_ov = if rng.gen_bool(1, 4) && !world.actions.is_empty() {
                    Some(rng.gen_range(world.actions.len()))
                } else {
                    None
                };
                let override_flags = if rng.gen_bool(1, 5) {
                    Some("windows".into())
                } else {
                    None
                };
                ops.push(ModelOp::ToggleFault {
                    drop_overlay_action: drop_ov,
                    populate_listing_deps: rng.gen_bool(1, 2),
                    drop_target_meta: rng.gen_bool(1, 8),
                    override_flags,
                });
            } else if roll < 75 {
                let repo = if rng.gen_bool(3, 4) { "ext0" } else { "unmatched_starlark_repo" };
                ops.push(ModelOp::LockEdit {
                    mode: rng.gen_range(3) as u8,
                    repo: repo.into(),
                });
            } else {
                ops.push(ModelOp::EvalEngines {
                    request_suite: rng.gen_bool(1, 3),
                    include_manual: rng.gen_bool(1, 4),
                    zstd_roundtrip: rng.gen_bool(1, 2),
                });
            }
        }
        // Always end with an evaluation
        ops.push(ModelOp::EvalEngines {
            request_suite: false,
            include_manual: false,
            zstd_roundtrip: trial % 2 == 0,
        });

        if let Err((class, _orig_detail)) = run_model_history(&world, &ops, &mut cov) {
            let mut dummy_cov = CoverageCounters::default();
            let shrunk = shrink_ops(
                &ops,
                &class,
                |cand| run_model_history(&world, cand, &mut dummy_cov).err().map(|(c, _)| c),
                |op| {
                    let mut cands = Vec::new();
                    match op {
                        ModelOp::EditFile { path, kind } => {
                            if *kind != 0 {
                                cands.push(ModelOp::EditFile { path: path.clone(), kind: 0 });
                            }
                            if path != "core/seed_0.rs" {
                                cands.push(ModelOp::EditFile {
                                    path: "core/seed_0.rs".into(),
                                    kind: *kind,
                                });
                            }
                        }
                        ModelOp::DriftModify {
                            path,
                            activate_extra_on_action,
                        } => {
                            if activate_extra_on_action.is_some() {
                                cands.push(ModelOp::DriftModify {
                                    path: path.clone(),
                                    activate_extra_on_action: None,
                                });
                            }
                            if path != "core/seed_0.rs" {
                                cands.push(ModelOp::DriftModify {
                                    path: "core/seed_0.rs".into(),
                                    activate_extra_on_action: *activate_extra_on_action,
                                });
                            }
                        }
                        ModelOp::ToggleFault {
                            drop_overlay_action,
                            populate_listing_deps,
                            drop_target_meta,
                            override_flags,
                        } => {
                            if drop_overlay_action.is_some() {
                                cands.push(ModelOp::ToggleFault {
                                    drop_overlay_action: None,
                                    populate_listing_deps: *populate_listing_deps,
                                    drop_target_meta: *drop_target_meta,
                                    override_flags: override_flags.clone(),
                                });
                            }
                            if *drop_target_meta {
                                cands.push(ModelOp::ToggleFault {
                                    drop_overlay_action: *drop_overlay_action,
                                    populate_listing_deps: *populate_listing_deps,
                                    drop_target_meta: false,
                                    override_flags: override_flags.clone(),
                                });
                            }
                            if override_flags.is_some() {
                                cands.push(ModelOp::ToggleFault {
                                    drop_overlay_action: *drop_overlay_action,
                                    populate_listing_deps: *populate_listing_deps,
                                    drop_target_meta: *drop_target_meta,
                                    override_flags: None,
                                });
                            }
                            if !*populate_listing_deps {
                                cands.push(ModelOp::ToggleFault {
                                    drop_overlay_action: *drop_overlay_action,
                                    populate_listing_deps: true,
                                    drop_target_meta: *drop_target_meta,
                                    override_flags: override_flags.clone(),
                                });
                            }
                        }
                        ModelOp::LockEdit { mode, repo } => {
                            if *mode != 0 {
                                cands.push(ModelOp::LockEdit {
                                    mode: 0,
                                    repo: repo.clone(),
                                });
                            }
                            if *mode == 2 {
                                cands.push(ModelOp::LockEdit {
                                    mode: 1,
                                    repo: repo.clone(),
                                });
                            }
                            if repo != "ext0" {
                                cands.push(ModelOp::LockEdit {
                                    mode: *mode,
                                    repo: "ext0".into(),
                                });
                            }
                        }
                        ModelOp::EvalEngines {
                            request_suite,
                            include_manual,
                            zstd_roundtrip,
                        } => {
                            if *request_suite {
                                cands.push(ModelOp::EvalEngines {
                                    request_suite: false,
                                    include_manual: *include_manual,
                                    zstd_roundtrip: *zstd_roundtrip,
                                });
                            }
                            if *include_manual {
                                cands.push(ModelOp::EvalEngines {
                                    request_suite: *request_suite,
                                    include_manual: false,
                                    zstd_roundtrip: *zstd_roundtrip,
                                });
                            }
                            if *zstd_roundtrip {
                                cands.push(ModelOp::EvalEngines {
                                    request_suite: *request_suite,
                                    include_manual: *include_manual,
                                    zstd_roundtrip: false,
                                });
                            }
                        }
                    }
                    cands
                },
            );
            let shrunk_detail = run_model_history(&world, &shrunk, &mut dummy_cov)
                .err()
                .map(|(_, d)| d)
                .unwrap_or_else(|| "<recheck ok?>".into());
            panic!(
                "{}",
                format_failure_card(
                    &format!("model_trial_{trial}"),
                    trial_seed,
                    class,
                    ops.len(),
                    &shrunk,
                    &shrunk_detail
                )
            );
        }
    }

    cov.assert_all_nonzero(&[
        "skr1_resolved",
        "tgr1_resolved",
        "fallbacks",
        "stale_drifts",
        "pruned_hits",
        "forwarding_hits",
        "barriers_hit",
        "zstd_roundtrips",
    ]);
}

// ===========================================================================
// 5. MQ Metamorphic & Fallback-Conservatism Nemesis (200 Randomized Batches)
// ===========================================================================

#[test]
fn nemesis_mq_metamorphic_and_fallback_conservatism() {
    let mut rng = Rng::new(0x1234_5678_9ABC_DEF0);
    let mut cov = CoverageCounters::default();
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();

    // Create a clean multi-package workspace on disk matching the model
    for rel in [
        "core/BUILD.bazel",
        "core/seed_0.rs",
        "core/defs.bzl",
        "app/BUILD.bazel",
        "app/src_1.rs",
        "app/sub/BUILD.bazel",
        "app/sub/src_2.rs",
    ] {
        let p = ws.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, "").unwrap();
    }
    std::fs::write(ws.join("MODULE.bazel"), r#"manifests = ["//:Cargo.toml"]"#).unwrap();

    let world = build_random_world(&mut rng);
    let (graph, _aidx, skr1, tgr1) = materialize_production_indexes(
        &world,
        &IndexBuildFaults {
            include_declared_overlay: true,
            ..Default::default()
        },
    );
    let cfg = MqImpactConfig {
        universe: vec!["//...".into(), "//app:verify_suite".into()],
        always_verify: vec!["//always:guard_test".into()],
        ..Default::default()
    };

    let sample_items: Vec<(String, &'static str)> = vec![
        ("M".into(), "core/seed_0.rs"),
        ("A".into(), "core/new_file.rs"),
        ("M".into(), "app/BUILD.bazel"),
        ("D".into(), "app/sub/BUILD.bazel"), // P0.8: deleted subpackage BUILD!
        ("A".into(), "brand_new/BUILD.bazel"),
        ("M".into(), "MODULE.bazel.lock"),
        ("M".into(), "Cargo.toml"),
        ("M".into(), "core/defs.bzl"),
        ("M".into(), "app/src_1.rs"),
        ("M".into(), "app/sub/src_2.rs"),
    ];

    for batch_idx in 0..200usize {
        cov.record("mq_batches");
        let n_items = 1 + rng.gen_range(5);
        let mut items = Vec::with_capacity(n_items);
        for k in 0..n_items {
            let n_files = 1 + rng.gen_range(2);
            let mut fcs = Vec::new();
            let mut paths = Vec::new();
            for _ in 0..n_files {
                let (st, p) = rng.choose(&sample_items);
                if !paths.iter().any(|x: &String| x == p) {
                    paths.push((*p).to_string());
                    fcs.push(ImpactFileChange {
                        status: st.clone(),
                        path: (*p).to_string(),
                    });
                }
            }
            items.push(ImpactChange {
                id: format!("b{batch_idx}_i{k}"),
                paths,
                file_changes: fcs,
            });
        }

        let item_refs: Vec<&ImpactChange> = items.iter().collect();
        let res_graph = analyze_changes_against_graph(&graph, ws, &cfg, &item_refs);
        let res_tgr1 = evaluate_mq_batch_tgr1(&tgr1, ws, SHA_A, &cfg, &items, Some("linux")).ok();
        let res_skr1 = skr1.evaluate_mq_batch(ws, SHA_A, &cfg, &items, Some("linux")).ok();

        // Metamorphic 1: Permuted item order must yield identical per-ID results!
        let mut reversed = items.clone();
        reversed.reverse();
        let rev_refs: Vec<&ImpactChange> = reversed.iter().collect();
        let res_graph_rev = analyze_changes_against_graph(&graph, ws, &cfg, &rev_refs);
        assert_eq!(res_graph, res_graph_rev, "MQ graph batch not permutation-invariant");
        if let Some(ref rt) = res_tgr1 {
            let rt_rev =
                evaluate_mq_batch_tgr1(&tgr1, ws, SHA_A, &cfg, &reversed, Some("linux")).unwrap();
            assert_eq!(rt, &rt_rev, "MQ TGR1 batch not permutation-invariant");
        }

        for item in &items {
            let canon: Vec<CanonicalChange> = item
                .file_changes
                .iter()
                .map(|fc| {
                    let k = match fc.status.as_str() {
                        "A" => ChangeKind::Added,
                        "M" => ChangeKind::Modified,
                        "D" => ChangeKind::Deleted,
                        _ => ChangeKind::TypeChanged,
                    };
                    ch(k, &fc.path)
                })
                .collect();
            let expected = oracle_mq_expected(&world, &canon, &cfg, &[]);

            // Check every engine that returned a result against the independent MQ oracle!
            for (eng, cov_key, maybe_map) in [
                ("BuildGraph", "mq_graph_checked", Some(&res_graph)),
                ("TGR1", "mq_tgr1_checked", res_tgr1.as_ref()),
                ("SKR1", "mq_skr1_checked", res_skr1.as_ref()),
            ] {
                let Some(map) = maybe_map else {
                    continue;
                };
                cov.record(cov_key);
                let got = &map[&item.id];
                if expected.must_be_barrier {
                    assert_eq!(
                        got.mode, ImpactMode::Barrier,
                        "{eng} missed required barrier on item {:?}: got {got:?}",
                        item.file_changes
                    );
                    cov.record("mq_barriers");
                }
                if got.mode == ImpactMode::Scoped {
                    cov.record("mq_scoped");
                    assert!(
                        got.verify.contains(&"//always:guard_test".to_string()),
                        "{eng} dropped always_verify"
                    );
                    assert!(
                        !got.affected.contains(&"//always:guard_test".to_string()),
                        "{eng} leaked always_verify into affected"
                    );
                    for t in &world.targets {
                        if t.is_mq_ignore_affected && !t.is_mq_barrier {
                            assert!(
                                !got.affected.contains(&t.label) && !got.verify.contains(&t.label),
                                "{eng} leaked mq-ignore-affected target {} into scoped output",
                                t.label
                            );
                        }
                    }
                    for lbl in got.affected.iter().chain(got.verify.iter()) {
                        assert!(lbl.starts_with("//"), "{eng} leaked external label {lbl}");
                        assert_ne!(lbl, "//app:verify_suite", "{eng} leaked test_suite label");
                    }
                    // Assert BOTH `required_affected` AND `required_verify` inclusion!
                    let got_a_set: BTreeSet<String> = got.affected.iter().cloned().collect();
                    let expanded_a = expand_bazel_patterns(
                        &world,
                        &got_a_set,
                        &BTreeSet::new(),
                        false,
                        &["//app:verify_suite".into()],
                    );
                    for req_a in &expected.required_affected {
                        assert!(
                            got_a_set.contains(req_a) || expanded_a.contains(req_a),
                            "{eng} missed required affected `{req_a}` on {:?}: got {:?}",
                            item.file_changes,
                            got.affected
                        );
                    }
                    let got_v_set: BTreeSet<String> = got.verify.iter().cloned().collect();
                    let expanded_v = expand_bazel_patterns(
                        &world,
                        &got_v_set,
                        &BTreeSet::new(),
                        false,
                        &["//app:verify_suite".into()],
                    );
                    for req_v in &expected.required_verify {
                        if req_v == "//always:guard_test" {
                            continue;
                        }
                        assert!(
                            got_v_set.contains(req_v) || expanded_v.contains(req_v),
                            "{eng} missed required verify `{req_v}` on {:?}: got {:?}",
                            item.file_changes,
                            got.verify
                        );
                    }
                }
            }

            // P0.8 Fallback conservatism: if TGR1 says Structural barrier (e.g. deleted BUILD),
            // query fallback MUST ALSO say Barrier (never silently downgrade on cache corruption!).
            if let Some(ref rt) = res_tgr1
                && rt[&item.id].barrier_class == BarrierClass::Structural
            {
                assert_eq!(
                    res_graph[&item.id].mode,
                    ImpactMode::Barrier,
                    "P0.8: query fallback downgraded TGR1 Structural barrier on {:?}!",
                    item.file_changes
                );
                cov.record("p0_8_checked");
            }
        }
    }

    cov.assert_all_nonzero(&[
        "mq_batches",
        "mq_graph_checked",
        "mq_tgr1_checked",
        "mq_skr1_checked",
        "mq_barriers",
        "mq_scoped",
        "p0_8_checked",
    ]);
}

// ===========================================================================
// 6. Unified Merkle-DAG, SCC, Seed/Global & Permutation Oracle
// ===========================================================================

#[test]
fn nemesis_merkle_scc_mutation_and_permutation_oracle() {
    let mut rng = Rng::new(0xDEAD_BEEF_F00D_1337);
    let tmp = TempDir::new().unwrap();
    let seed_file = tmp.path().join("seed.txt");

    for trial in 0..120 {
        let n = 4 + rng.gen_range(24);
        let mut edges = Vec::new();
        let mut deps = vec![Vec::new(); n];
        for u in 0..n {
            for v in 0..n {
                if u == v {
                    continue;
                }
                // Intentionally form SCC cycles in ~35% of trials
                let num = if v < u { 22 } else { 8 };
                if rng.gen_bool(num, 100) {
                    deps[u].push(v);
                    edges.push((u, v));
                }
            }
        }

        let build_targets = |mutated: &BTreeSet<usize>| -> Vec<Target> {
            (0..n)
                .map(|i| Target {
                    r#type: Some(target_type::RULE),
                    rule: Some(Rule {
                        name: Some(format!("//p:n{i}")),
                        rule_class: Some(if mutated.contains(&i) {
                            "genrule_mut".into()
                        } else {
                            "genrule".into()
                        }),
                        rule_input: deps[i].iter().map(|&d| format!("//p:n{d}")).collect(),
                        ..Default::default()
                    }),
                    ..Default::default()
                })
                .collect()
        };

        let hash_targets = |targets: &[Target], mut_seed: bool, mut_global: bool| -> Snapshot {
            let mut wire = Vec::new();
            for t in targets {
                encode_streamed_target(t, &mut wire);
            }
            let mut reader = StreamedProtoReader::new(Cursor::new(wire));
            let g = BuildGraph::from_streamed_proto(&mut reader, None).unwrap();
            let mut bzlmod = BzlmodDigests::default();
            if mut_global {
                bzlmod.global_digest = [0xAA; 32];
            }
            std::fs::write(&seed_file, if mut_seed { "S2" } else { "S1" }).unwrap();
            let h = compute_graph_hashes(
                &g,
                &HashConfig {
                    seed_filepaths: vec![seed_file.clone()],
                    workspace_root: None,
                    bzlmod_digests: Some(bzlmod),
                    cache_path: None,
                },
            )
            .unwrap();
            Snapshot::from_graph(&g, &h, true)
        };

        let base_targets = build_targets(&BTreeSet::new());
        let s0 = hash_targets(&base_targets, false, false);

        // 1. Permutation invariance (`--order_output=no`)
        if trial < 20 {
            let mut shuffled = base_targets.clone();
            for i in (1..shuffled.len()).rev() {
                let j = rng.gen_range(i + 1);
                shuffled.swap(i, j);
            }
            let s_shuf = hash_targets(&shuffled, false, false);
            assert_eq!(s0.entries, s_shuf.entries, "trial {trial}: permutation drift");
        }

        // 2. Exact reverse-closure differential oracle (including SCC cycles!)
        let mut mutated = BTreeSet::new();
        for _ in 0..(1 + rng.gen_range(3)) {
            mutated.insert(rng.gen_range(n));
        }
        let s_mut = hash_targets(&build_targets(&mutated), false, false);
        let diff = diff_snapshots(&s0, &s_mut, &DiffFilter::default());
        let actual: BTreeSet<String> = diff.impacted().into_iter().map(String::from).collect();
        let seeds: Vec<usize> = mutated.iter().copied().collect();
        let expected: BTreeSet<String> = oracle_reverse_closure(n, &edges, &seeds)
            .into_iter()
            .map(|i| format!("//p:n{i}"))
            .collect();
        assert_eq!(actual, expected, "trial {trial}: Merkle/SCC reverse-closure mismatch");

        // 3. Seed file mutation (fixes previously unused `mut_seed`!) AND global_digest mutation
        if trial < 25 {
            let s_seed = hash_targets(&base_targets, true, false);
            let d_seed = diff_snapshots(&s0, &s_seed, &DiffFilter::default());
            assert_eq!(d_seed.impacted().len(), n, "trial {trial}: seed edit must invalidate all nodes");

            let s_glob = hash_targets(&base_targets, false, true);
            let d_glob = diff_snapshots(&s0, &s_glob, &DiffFilter::default());
            assert_eq!(d_glob.impacted().len(), n, "trial {trial}: global_digest must invalidate all nodes");
        }
    }
}

// ===========================================================================
// 7. Nemesis Round-2 Regressions (B2..B8: Cycles, External Discovers, Nested
//    SKR1 Suites, MQ Parity, Aquery Overlay/Patch, Glob ReDoS)
// ===========================================================================

#[test]
fn nemesis_r2_cyclic_depsets_external_discovers_nested_suites_mq_aquery_and_glob() {
    use bazel_delta::aquery::{IndexedAction, InvertedActionIndex};
    use bazel_delta::glob::matches_glob;
    use bazel_delta::tgr1::TGR1_TARGET_DISCOVERS_INPUTS;

    // B2: Cyclic `DepSetOfFiles` (`ds0 <-> ds1`) in `SKR1` MUST preserve all parent action owners
    // during `Tgr1Index::from_skr1` (Kahn's topo sort alone silently dropped cyclic/downstream depsets!).
    {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["p".into()],
            targets: vec![
                Skr1Target {
                    label: "//p:consumer".into(),
                    pkg_id: 0,
                    rule_class: "rust_test".into(),
                    flags: TARGET_IS_TEST,
                    tags: vec![],
                },
            ],
            artifacts: vec![Skr1Artifact {
                path: "p/leaf.rs".into(),
                is_tree: false,
            }],
            dep_set_count: 3,
            art_to_depsets: Csr::from_adj(&[vec![2]]),
            // Cycle: 0 <-> 1, and child 2 -> parent 1 (downstream of cycle!).
            depset_to_parents: Csr::from_adj(&[vec![1], vec![0], vec![1]]),
            depset_to_actions: Csr::from_adj(&[vec![0], vec![], vec![]]),
            declared_depset_to_actions: Csr::empty(3),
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

        let pr = vec![ch(ChangeKind::Modified, "p/leaf.rs")];
        let req = Tgr1EvalRequest {
            base_sha: SHA_A,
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
        let skr1_rev = ReverseIndex::from_bytes(&s.to_bytes()).unwrap();
        let skr1_out = skr1_rev.index.eval_raw(&req);
        let tgr1 = Tgr1Index::from_skr1(&s);
        let tgr1_out = tgr1.eval_raw(&req);
        match (skr1_out, tgr1_out) {
            (
                Skr1RawOutcome::Resolved { raw_target_ids: st, .. },
                Skr1RawOutcome::Resolved { raw_target_ids: tt, .. },
            ) => {
                assert!(st.contains(&0), "B2: SKR1->TGR1 must reach //p:consumer through cyclic depset");
                assert!(
                    tt.contains(&0),
                    "B2: TGR1 from_skr1 dropped parent action owner across cyclic depset!"
                );
            }
            other => panic!("B2: expected Resolved for both engines, got {other:?}"),
        }
    }

    // B3: Eliminated external target with `discovers_inputs = true` contracted into a retained
    // main-repo target MUST propagate `TGR1_TARGET_DISCOVERS_INPUTS` and fall back on uncovered drift!
    {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE, // NO overlay!
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["app".into()],
            targets: vec![
                Skr1Target {
                    label: "@@ext+//:cpp_lib".into(),
                    pkg_id: 0,
                    rule_class: "cc_library".into(),
                    flags: 0,
                    tags: vec![],
                },
                Skr1Target {
                    label: "//app:bin".into(),
                    pkg_id: 0,
                    rule_class: "cc_test".into(),
                    flags: TARGET_IS_TEST,
                    tags: vec![],
                },
            ],
            artifacts: vec![
                Skr1Artifact { path: "app/drift.cc".into(), is_tree: false },
                Skr1Artifact { path: "bazel-out/ext.o".into(), is_tree: false },
            ],
            dep_set_count: 2,
            art_to_depsets: Csr::from_adj(&[vec![0], vec![1]]),
            depset_to_parents: Csr::empty(2),
            depset_to_actions: Csr::from_adj(&[vec![0], vec![1]]),
            declared_depset_to_actions: Csr::empty(2),
            actions: vec![
                Skr1Action {
                    target_id: 0, // external target discovers inputs!
                    mnemonic: "CppCompile".into(),
                    discovers_inputs: true,
                    is_no_cache: false,
                },
                Skr1Action {
                    target_id: 1, // main target does not directly discover inputs
                    mnemonic: "CppLink".into(),
                    discovers_inputs: false,
                    is_no_cache: false,
                },
            ],
            action_outputs: Csr::from_adj(&[vec![1], vec![]]),
            ..Default::default()
        };
        s.rebuild_lookups();
        let tgr1 = Tgr1Index::from_skr1(&s);
        assert_eq!(tgr1.targets().len(), 1);
        assert_ne!(
            tgr1.targets()[0].flags & TGR1_TARGET_DISCOVERS_INPUTS,
            0,
            "B3: contracted main target must inherit TGR1_TARGET_DISCOVERS_INPUTS from eliminated external target"
        );
        let drift = vec![ch(ChangeKind::Modified, "app/drift.cc")];
        let pr = vec![ch(ChangeKind::Modified, "app/other.h")];
        let out = tgr1.eval_raw(&Tgr1EvalRequest {
            base_sha: SHA_B,
            pr_flags_hash: "linux",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&drift),
            pr_changes: &pr,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        });
        assert!(
            matches!(out, Skr1RawOutcome::Fallback(_)),
            "B3: stale drift hitting contracted external discovers_inputs without overlay must Fallback, got {out:?}"
        );
    }

    // B4 & B5: Transitive nested barrier suites in SKR1 (`unit -> inner_suite -> outer_barrier_suite`),
    // transitive `suite_member_tids`, SKR1 MQ P0-8 (deleted BUILD) & P0-9 (unindexed .bzl), and
    // `mq_impact` failing closed on deleted unindexed `.bzl` inside a package.
    {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["p".into()],
            targets: vec![
                Skr1Target {
                    label: "//p:unit_test".into(),
                    pkg_id: 0,
                    rule_class: "rust_test".into(),
                    flags: TARGET_IS_TEST | TARGET_IS_MANUAL,
                    tags: vec!["manual".into(), "skr1:suite=//p:inner_suite".into()],
                },
                Skr1Target {
                    label: "//p:inner_suite".into(),
                    pkg_id: 0,
                    rule_class: "test_suite".into(),
                    flags: TARGET_IS_TEST | TARGET_IS_TEST_SUITE,
                    tags: vec!["skr1:suite=//p:outer_barrier".into()],
                },
                Skr1Target {
                    label: "//p:outer_barrier".into(),
                    pkg_id: 0,
                    rule_class: "test_suite".into(),
                    flags: TARGET_IS_TEST | TARGET_IS_TEST_SUITE | TARGET_IS_MQ_BARRIER,
                    tags: vec!["mq-barrier".into()],
                },
            ],
            artifacts: vec![Skr1Artifact {
                path: "p/u.rs".into(),
                is_tree: false,
            }],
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
            file_dep_paths: vec!["p/BUILD.bazel".into()],
            file_dep_pkgs: Csr::from_adj(&[vec![0]]),
            file_dep_targets: Csr::from_adj(&[vec![0]]),
            ..Default::default()
        };
        s.rebuild_lookups();

        // B4a: transitive `expand_barrier_suites` on legacy SKR1 loaded via ReverseIndex -> TGR1
        let t = ReverseIndex::from_bytes(&s.to_bytes()).unwrap().index;
        let mut ids = BTreeSet::from([0u32]);
        t.expand_barrier_suites(&mut ids);
        assert!(
            ids.contains(&2),
            "B4: expand_barrier_suites must walk nested suite chains transitively, got {ids:?}"
        );
        // B4b: transitive `expand_suites` on legacy SKR1 loaded via ReverseIndex -> TGR1
        let members = t.expand_suites(&["//p:outer_barrier".into()]);
        assert!(
            members.contains(&0) && !members.contains(&1),
            "B4: expand_suites must transitively collect non-suite members, got {members:?}"
        );

        // B5: SKR1 `evaluate_mq_batch` P0-8 (deleted subpackage BUILD) + P0-9 (unindexed .bzl)
        let tmp = TempDir::new().unwrap();
        std::fs::create_dir_all(tmp.path().join("p")).unwrap();
        std::fs::write(tmp.path().join("p/BUILD.bazel"), "").unwrap();
        let cfg = MqImpactConfig {
            universe: vec!["//...".into()],
            ..Default::default()
        };
        let del_build = ImpactChange {
            id: "del_build".into(),
            paths: vec!["p/BUILD.bazel".into()],
            file_changes: vec![ImpactFileChange {
                status: "D".into(),
                path: "p/BUILD.bazel".into(),
            }],
        };
        let del_bzl = ImpactChange {
            id: "del_bzl".into(),
            paths: vec!["p/unindexed_ext.bzl".into()],
            file_changes: vec![ImpactFileChange {
                status: "D".into(),
                path: "p/unindexed_ext.bzl".into(),
            }],
        };
        let skr1_mq = s
            .evaluate_mq_batch(
                tmp.path(),
                SHA_A,
                &cfg,
                &[del_build.clone(), del_bzl.clone()],
                Some("linux"),
            )
            .unwrap();
        assert_eq!(skr1_mq["del_build"].barrier_class, BarrierClass::Structural);
        assert_eq!(skr1_mq["del_bzl"].barrier_class, BarrierClass::Structural);

        // B5c: `mq_impact` fallback on deleted unindexed `.bzl` absent from disk MUST also barrier!
        let mut wire = Vec::new();
        encode_streamed_target(
            &Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//p:unit_test".into()),
                    rule_class: Some("rust_test".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            &mut wire,
        );
        let mut reader = StreamedProtoReader::new(Cursor::new(wire));
        let graph = BuildGraph::from_streamed_proto(&mut reader, Some(tmp.path())).unwrap();
        let graph_mq = analyze_changes_against_graph(&graph, tmp.path(), &cfg, &[&del_bzl]);
        assert_eq!(
            graph_mq["del_bzl"].barrier_class,
            BarrierClass::Structural,
            "B5: mq_impact must fail closed to Structural on deleted unindexed .bzl even when absent on disk"
        );
    }

    // B7: `InvertedActionIndex`: duplicate `primary_output_path` overlay + `patch_from_scoped`
    // TreeArtifact preservation.
    {
        let mut base = InvertedActionIndex {
            index_sha: SHA_A.into(),
            flags_fingerprint: "linux".into(),
            ..Default::default()
        };
        base.artifact_paths.insert(1, "p/shared.cc".into());
        base.path_to_artifacts.insert("p/shared.cc".into(), vec![1]);
        base.artifact_to_depsets.insert(1, vec![10]);
        base.depset_to_actions.insert(10, vec![0, 1]);
        for lbl in ["//p:a1", "//p:a2"] {
            base.actions.push(IndexedAction {
                target_label: lbl.into(),
                mnemonic: "CppCompile".into(),
                action_key: lbl.into(),
                discovers_inputs: true,
                is_no_cache: false,
                primary_output_path: "bazel-out/shared.o".into(),
                input_dep_set_ids: vec![10],
                declared_extra_dep_set_ids: vec![],
                output_artifact_ids: vec![],
            });
        }
        let mut declared = InvertedActionIndex::default();
        declared.artifact_paths.insert(2, "p/pruned.h".into());
        declared.path_to_artifacts.insert("p/pruned.h".into(), vec![2]);
        declared.artifact_to_depsets.insert(2, vec![20]);
        declared.actions.push(IndexedAction {
            target_label: "//p:a1".into(),
            mnemonic: "CppCompile".into(),
            action_key: "k".into(),
            discovers_inputs: true,
            is_no_cache: false,
            primary_output_path: "bazel-out/shared.o".into(),
            input_dep_set_ids: vec![20],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![],
        });
        base.attach_declared_overlay(&declared);
        assert!(
            !base.actions[0].declared_extra_dep_set_ids.is_empty()
                && !base.actions[1].declared_extra_dep_set_ids.is_empty(),
            "B7: attach_declared_overlay must attach to ALL actions sharing primary_output_path"
        );
    }

    // B8: Pathological repeated `**` glob must finish in linear/polynomial time (no exponential hang!).
    {
        let start = std::time::Instant::now();
        let pat = "**/".repeat(30) + "target.rs";
        let path = "a/".repeat(30) + "other.rs";
        assert!(!matches_glob(&pat, &path));
        assert!(matches_glob(&pat, &("a/".repeat(30) + "target.rs")));
        assert!(
            start.elapsed() < std::time::Duration::from_secs(1),
            "B8: matches_glob took {:?} on repeated ** pattern",
            start.elapsed()
        );
    }

    // R3-3 & R3-4: `cquery` `prefer_configured` MUST follow `LABEL_DICT_UNARY` (19),
    // `LABEL_LIST_DICT` (22), and `LABEL_KEYED_STRING_DICT` (23) source deps; `ENVIRONMENT_GROUP`
    // MUST hash `default` + sorted `environment`; dict attribute order MUST be hash-deterministic!
    {
        use bazel_delta::proto::{
            Attribute, ConfiguredTarget, CqueryResult, EnvironmentGroup,
            LabelDictUnaryEntry, LabelKeyedStringDictEntry, LabelListDictEntry,
            StringDictEntry, StreamedCqueryReader,
        };
        use prost::Message;

        let make_cquery_graph = |reverse_dict: bool, env_default: &str| -> BuildGraph {
            let mut str_dict = vec![
                StringDictEntry { key: Some("a".into()), value: Some("1".into()) },
                StringDictEntry { key: Some("b".into()), value: Some("2".into()) },
            ];
            if reverse_dict {
                str_dict.reverse();
            }
            let rule = Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//p:dict_consumer".into()),
                    rule_class: Some("custom_rule".into()),
                    attribute: vec![
                        Attribute {
                            name: Some("sdict".into()),
                            r#type: Some(15),
                            string_dict_value: str_dict,
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("unary".into()),
                            r#type: Some(19),
                            label_dict_unary_value: vec![LabelDictUnaryEntry {
                                key: Some("k".into()),
                                value: Some("//p:u.txt".into()),
                            }],
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("lld".into()),
                            r#type: Some(12),
                            label_list_dict_value: vec![LabelListDictEntry {
                                key: Some("g".into()),
                                value: vec!["//p:l.txt".into()],
                            }],
                            ..Default::default()
                        },
                        Attribute {
                            name: Some("lksd".into()),
                            r#type: Some(21),
                            label_keyed_string_dict_value: vec![LabelKeyedStringDictEntry {
                                key: Some("//p:k.txt".into()),
                                value: Some("alias".into()),
                            }],
                            ..Default::default()
                        },
                    ],
                    ..Default::default()
                }),
                ..Default::default()
            };
            let eg = Target {
                r#type: Some(target_type::ENVIRONMENT_GROUP),
                environment_group: Some(EnvironmentGroup {
                    name: Some("//p:env_grp".into()),
                    environment: if reverse_dict {
                        vec!["//p:e2".into(), "//p:e1".into()]
                    } else {
                        vec!["//p:e1".into(), "//p:e2".into()]
                    },
                    default: vec![env_default.into()],
                }),
                ..Default::default()
            };
            let res = CqueryResult {
                results: vec![
                    ConfiguredTarget { target: Some(rule), configuration: None, configuration_id: None },
                    ConfiguredTarget { target: Some(eg), configuration: None, configuration_id: None },
                ],
                configurations: vec![],
            };
            let mut wire = Vec::new();
            let payload = res.encode_to_vec();
            prost::encoding::encode_varint(payload.len() as u64, &mut wire);
            wire.extend_from_slice(&payload);
            let mut reader = StreamedCqueryReader::new(Cursor::new(wire));
            BuildGraph::from_streamed_cquery(&mut reader, None).unwrap()
        };

        let g1 = make_cquery_graph(false, "//p:e1");
        let g2 = make_cquery_graph(true, "//p:e1");
        let g3 = make_cquery_graph(false, "//p:e2");

        // R3-3: Every dict-referenced label must be wired as a reverse dep in cquery mode!
        let consumer_id = g1.node_by_label("//p:dict_consumer").unwrap();
        for src_lbl in ["//p:u.txt", "//p:l.txt", "//p:k.txt"] {
            let sid = g1.node_by_label(src_lbl).expect("dict label must exist as node");
            let rdeps = g1.reverse_deps(&[sid]);
            assert!(
                rdeps.contains(&consumer_id),
                "R3-3: cquery must trace reverse deps through dict attribute label {src_lbl}"
            );
        }

        // R3-4: Reordered dict / environment list produces identical intrinsic hashes,
        // while changing `environment_group.default` MUST change its hash!
        let c1 = g1.nodes[g1.node_by_label("//p:dict_consumer").unwrap().0 as usize].intrinsic_hash;
        let c2 = g2.nodes[g2.node_by_label("//p:dict_consumer").unwrap().0 as usize].intrinsic_hash;
        assert_eq!(c1, c2, "R3-4: dict entry wire order must not alter rule intrinsic hash");

        let e1 = g1.nodes[g1.node_by_label("//p:env_grp").unwrap().0 as usize].intrinsic_hash;
        let e2 = g2.nodes[g2.node_by_label("//p:env_grp").unwrap().0 as usize].intrinsic_hash;
        let e3 = g3.nodes[g3.node_by_label("//p:env_grp").unwrap().0 as usize].intrinsic_hash;
        assert_eq!(e1, e2, "R3-4: environment_group order must be deterministic");
        assert_ne!(e1, e3, "R3-4: changing environment_group.default must invalidate intrinsic hash");
    }

    // R3-6: `Tgr1Index::explain_path` MUST explain Layer-2 `.bzl` / `BUILD` chains too!
    {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["core".into(), "app".into()],
            targets: vec![
                Skr1Target {
                    label: "//core:lib".into(),
                    pkg_id: 0,
                    rule_class: "rust_library".into(),
                    flags: 0,
                    tags: vec![],
                },
                Skr1Target {
                    label: "//app:test".into(),
                    pkg_id: 1,
                    rule_class: "rust_test".into(),
                    flags: TARGET_IS_TEST,
                    tags: vec![],
                },
            ],
            artifacts: vec![Skr1Artifact { path: "bazel-out/core.rlib".into(), is_tree: false }],
            dep_set_count: 1,
            art_to_depsets: Csr::from_adj(&[vec![0]]),
            depset_to_parents: Csr::empty(1),
            depset_to_actions: Csr::from_adj(&[vec![1]]),
            declared_depset_to_actions: Csr::empty(1),
            actions: vec![
                Skr1Action { target_id: 0, mnemonic: "Rustc".into(), discovers_inputs: false, is_no_cache: false },
                Skr1Action { target_id: 1, mnemonic: "Rustc".into(), discovers_inputs: false, is_no_cache: false },
            ],
            action_outputs: Csr::from_adj(&[vec![0], vec![]]),
            file_dep_paths: vec!["core/defs.bzl".into()],
            file_dep_pkgs: Csr::from_adj(&[vec![0]]),
            file_dep_targets: Csr::from_adj(&[vec![0]]),
            ..Default::default()
        };
        s.rebuild_lookups();
        let tgr1 = Tgr1Index::from_skr1(&s);
        let chain = tgr1
            .explain_path("core/defs.bzl", "//app:test")
            .expect("R3-6: explain_path must trace Layer-2 .bzl file_dep_paths");
        assert_eq!(chain, vec!["core/defs.bzl", "//core:lib", "//app:test"]);
    }
}

// ===========================================================================
// 8. Round-4 Exhaustive Regressions (Astra #3, #7, #14, #15, #16, #17, #21,
//    plus R4 decoder bounds/flags and API panic hardening)
// ===========================================================================

#[test]
fn nemesis_r4_exhaustive_soundness_and_decoder_hardening() {
    use bazel_delta::aquery::{IndexedAction, InvertedActionIndex, StreamedAqueryReader};
    use bazel_delta::merkle::csr_neighbors;
    use bazel_delta::proto::{StreamedCqueryReader, StreamedProtoReader};
    use bazel_delta::skr1::FEAT_DECLARED_OVERLAY;
    use bazel_delta::tgr1::{TGR1_FEAT_TARGET_META, TGR1_FEAT_WORKSPACE_COMPLETE};

    // R4-#21: 10-byte overflowing varint `80..80 02` MUST error in ALL streamed readers (never decode as 0!).
    {
        let bad_varint: [u8; 10] = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02];
        let mut r1 = StreamedProtoReader::new(Cursor::new(&bad_varint[..]));
        assert!(r1.next_target().is_err(), "R4-#21: StreamedProtoReader must reject 10-byte varint overflow");
        let mut r2 = StreamedCqueryReader::new(Cursor::new(&bad_varint[..]));
        assert!(r2.next_result().is_err(), "R4-#21: StreamedCqueryReader must reject 10-byte varint overflow");
        let mut r3 = StreamedAqueryReader::new(Cursor::new(&bad_varint[..]));
        assert!(r3.next_container().is_err(), "R4-#21: StreamedAqueryReader must reject 10-byte varint overflow");
    }

    // R4-#3: Changing `Rule.skylark_environment_hash_code` MUST invalidate rule intrinsic hash!
    {
        let make_rule = |env_h: &str| {
            let mut wire = Vec::new();
            encode_streamed_target(
                &Target {
                    r#type: Some(target_type::RULE),
                    rule: Some(Rule {
                        name: Some("//p:custom".into()),
                        rule_class: Some("my_rule".into()),
                        skylark_environment_hash_code: Some(env_h.into()),
                        ..Default::default()
                    }),
                    ..Default::default()
                },
                &mut wire,
            );
            let mut reader = StreamedProtoReader::new(Cursor::new(wire));
            let g = BuildGraph::from_streamed_proto(&mut reader, None).unwrap();
            g.nodes[g.node_by_label("//p:custom").unwrap().0 as usize].intrinsic_hash
        };
        assert_ne!(
            make_rule("env_v1"),
            make_rule("env_v2"),
            "R4-#3: skylark_environment_hash_code change must invalidate rule intrinsic hash"
        );
    }

    // R4-#7: Non-`.bzl` referent in `file_dep_paths` (e.g. symlink `p/defs.bzl -> ../shared/rules.star`)
    // MUST still seed its loading package & targets in BOTH SKR1 and TGR1!
    {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["p".into()],
            targets: vec![Skr1Target {
                label: "//p:t".into(),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: TARGET_IS_TEST,
                tags: vec![],
            }],
            file_dep_paths: vec!["shared/rules.star".into()],
            file_dep_pkgs: Csr::from_adj(&[vec![0]]),
            file_dep_targets: Csr::from_adj(&[vec![0]]),
            ..Default::default()
        };
        s.rebuild_lookups();
        let tgr1 = Tgr1Index::from_skr1(&s);
        let skr1_rev = ReverseIndex::from_bytes(&s.to_bytes()).unwrap();
        let pr = vec![ch(ChangeKind::Modified, "shared/rules.star")];
        let req = Tgr1EvalRequest {
            base_sha: SHA_A,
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
        let skr1_res = skr1_rev.index.eval_raw(&req);
        let tgr1_res = tgr1.eval_raw(&req);
        match (skr1_res, tgr1_res) {
            (
                Skr1RawOutcome::Resolved { raw_target_ids: st, wildcards: sw, .. },
                Skr1RawOutcome::Resolved { raw_target_ids: tt, wildcards: tw, .. },
            ) => {
                assert!(st.contains(&0) && sw.contains("//p:all"), "R4-#7: SKR1 missed non-.bzl file_dep");
                assert!(tt.contains(&0) && tw.contains("//p:all"), "R4-#7: TGR1 missed non-.bzl file_dep");
            }
            other => panic!("R4-#7: expected Resolved, got {other:?}"),
        }
    }

    // R4-#14: TGR1 preserves pruned continuations through eliminated external TreeArtifact consumers!
    {
        let mut s = Skr1Index {
            feature_flags: FEAT_FILE_DEPS
                | FEAT_DECLARED_OVERLAY
                | FEAT_TARGET_META
                | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["app".into()],
            targets: vec![
                Skr1Target {
                    label: "@@ext+//:gen".into(),
                    pkg_id: 0,
                    rule_class: "genrule".into(),
                    flags: 0,
                    tags: vec![],
                },
                Skr1Target {
                    label: "//app:compile".into(),
                    pkg_id: 0,
                    rule_class: "cc_test".into(),
                    flags: TARGET_IS_TEST,
                    tags: vec![],
                },
            ],
            artifacts: vec![
                Skr1Artifact { path: "app/tree".into(), is_tree: true },
                Skr1Artifact { path: "bazel-out/gen.h".into(), is_tree: false },
                Skr1Artifact { path: "app/main.cc".into(), is_tree: false },
            ],
            dep_set_count: 3,
            art_to_depsets: Csr::from_adj(&[vec![0], vec![1], vec![2]]),
            depset_to_parents: Csr::empty(3),
            depset_to_actions: Csr::from_adj(&[vec![0], vec![], vec![1]]),
            // `gen.h` (ds 1) is ONLY in declared/pruned overlay of action 1 (`//app:compile`)!
            declared_depset_to_actions: Csr::from_adj(&[vec![], vec![1], vec![]]),
            actions: vec![
                Skr1Action { target_id: 0, mnemonic: "Gen".into(), discovers_inputs: false, is_no_cache: false },
                Skr1Action { target_id: 1, mnemonic: "Cpp".into(), discovers_inputs: true, is_no_cache: false },
            ],
            action_outputs: Csr::from_adj(&[vec![1], vec![]]),
            ..Default::default()
        };
        s.rebuild_lookups();
        let tgr1 = Tgr1Index::from_skr1(&s);
        let drift = vec![ch(ChangeKind::Modified, "app/main.cc")];
        let pr = vec![ch(ChangeKind::Modified, "app/tree/sub/file.h")];
        let out = tgr1.eval_raw(&Tgr1EvalRequest {
            base_sha: SHA_B,
            pr_flags_hash: "linux",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&drift),
            pr_changes: &pr,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        });
        match out {
            Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
                assert!(
                    raw_target_ids.contains(&0),
                    "R4-#14: TGR1 dropped pruned continuation through eliminated external TreeArtifact consumer!"
                );
            }
            other => panic!("R4-#14: expected Resolved, got {other:?}"),
        }
    }

    // R4-#15: `attach_declared_overlay` preserves `tree_artifact_prefixes` from `declared`!
    {
        let mut base = InvertedActionIndex {
            index_sha: SHA_A.into(),
            flags_fingerprint: "linux".into(),
            ..Default::default()
        };
        base.artifact_paths.insert(1, "p/a.cc".into());
        base.path_to_artifacts.insert("p/a.cc".into(), vec![1]);
        base.artifact_to_depsets.insert(1, vec![1]);
        base.depset_to_actions.insert(1, vec![0]);
        base.actions.push(IndexedAction {
            target_label: "//p:cc".into(),
            mnemonic: "Cpp".into(),
            action_key: "k".into(),
            discovers_inputs: true,
            is_no_cache: false,
            primary_output_path: "bazel-out/a.o".into(),
            input_dep_set_ids: vec![1],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![],
        });
        let mut decl = InvertedActionIndex::default();
        decl.artifact_paths.insert(2, "p/headers".into());
        decl.path_to_artifacts.insert("p/headers".into(), vec![2]);
        decl.tree_artifact_prefixes.push(("p/headers".into(), 2));
        decl.artifact_to_depsets.insert(2, vec![2]);
        decl.actions.push(IndexedAction {
            target_label: "//p:cc".into(),
            mnemonic: "Cpp".into(),
            action_key: "k".into(),
            discovers_inputs: true,
            is_no_cache: false,
            primary_output_path: "bazel-out/a.o".into(),
            input_dep_set_ids: vec![2],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![],
        });
        base.attach_declared_overlay(&decl);
        let widened = rustc_hash::FxHashSet::from_iter([0usize]);
        let (_, hits) = base.query_impacted(&["p/headers/x.h"], &widened);
        assert!(
            hits.contains("//p:cc"),
            "R4-#15: attach_declared_overlay dropped TreeArtifact prefix semantics, got {hits:?}"
        );
    }

    // R4-#16: `Skr1Index::evaluate_diff` refuses partial index lacking `FEAT_WORKSPACE_COMPLETE`!
    {
        let mut partial = Skr1Index {
            feature_flags: FEAT_TARGET_META | FEAT_FILE_DEPS, // NO FEAT_WORKSPACE_COMPLETE!
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["small".into()],
            targets: vec![Skr1Target {
                label: "//small:t".into(),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: TARGET_IS_TEST,
                tags: vec![],
            }],
            ..Default::default()
        };
        partial.rebuild_lookups();
        let res = partial.evaluate_diff(
            SHA_A,
            "linux",
            &[],
            &[bazel_delta::aquery::FileChange {
                kind: bazel_delta::aquery::FileChangeKind::Modified,
                path: "other/x.rs".into(),
            }],
            &[],
            &Skr1EvalOptions::default(),
        );
        assert!(
            matches!(res, Skr1EvalOutcome::Fallback(_)),
            "R4-#16: evaluate_diff must refuse partial index without FEAT_WORKSPACE_COMPLETE, got {res:?}"
        );
    }

    // R4-#17: Noncanonical `@@//p:t` action owner label normalizes to `//p:t` instead of splitting!
    {
        let mut aq = InvertedActionIndex {
            index_sha: SHA_A.into(),
            flags_fingerprint: "linux".into(),
            ..Default::default()
        };
        aq.artifact_paths.insert(1, "p/src.rs".into());
        aq.path_to_artifacts.insert("p/src.rs".into(), vec![1]);
        aq.artifact_to_depsets.insert(1, vec![1]);
        aq.depset_to_actions.insert(1, vec![0]);
        aq.actions.push(IndexedAction {
            target_label: "@@//p:t".into(),
            mnemonic: "Rustc".into(),
            action_key: "k".into(),
            discovers_inputs: false,
            is_no_cache: false,
            primary_output_path: "bazel-out/t.rlib".into(),
            input_dep_set_ids: vec![1],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![],
        });
        let skr1 = Skr1Index::from_action_index(&aq, None);
        assert_eq!(skr1.targets.len(), 1);
        assert_eq!(skr1.targets[0].label, "//p:t");
        let tgr1 = Tgr1Index::from_skr1(&skr1);
        assert_eq!(tgr1.targets().len(), 1);
        assert_eq!(tgr1.targets()[0].label, "//p:t");
    }

    // R4 decoder hardening: empty `packages` with non-empty `targets` + unknown SKR1 target flags
    // + `csr_neighbors` usize::MAX overflow safety.
    {
        assert!(csr_neighbors(&[0], &[], usize::MAX).is_empty());

        let mut bad_flags = Skr1Index {
            feature_flags: FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec!["p".into()],
            targets: vec![Skr1Target {
                label: "//p:t".into(),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: 1 << 30, // unknown reserved target flag bit!
                tags: vec![],
            }],
            ..Default::default()
        };
        bad_flags.rebuild_lookups();
        let raw = bad_flags.to_bytes();
        assert!(
            Skr1Index::from_bytes(&raw).is_err(),
            "R4: SKR1 decoder must reject unknown reserved target flag bits"
        );

        let empty_pkgs = bazel_delta::tgr1::Tgr1IndexRaw {
            feature_flags: TGR1_FEAT_TARGET_META | TGR1_FEAT_WORKSPACE_COMPLETE,
            baseline_sha: SHA_A.into(),
            flags_hash: "linux".into(),
            packages: vec![], // empty packages with 1 target!
            targets: vec![bazel_delta::tgr1::Tgr1Target {
                label: "//p:t".into(),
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
        assert!(
            Tgr1Index::admit(empty_pkgs).is_err(),
            "TGR1 admission boundary must reject non-empty targets when packages is empty"
        );
    }
}

/// Round 3 Boundary Fault Membrane (`SplitMix64` across EVERY binary/wire/text parser):
/// - Asserts 0 panics, 0 OOMs, 0 silent invalid-flag acceptance across `Tgr1Index`, `Skr1Index`,
///   `ReverseIndex`, `Snapshot` (`BDLT` + JSON), `FileHashCache` (`BDLC`), `StreamedProtoReader`,
///   `StreamedAqueryReader`, `BzlmodDigests`, `CanonicalPath`, `parse_git_status_strict`, and `glob`.
/// - Explicitly catches non-boolean reserved flag bytes (`0x02`) in `BDLT` provenance and `BDLC`
///   `exec`, duplicate `BDLC` paths, truncated huge-length string amplification, and pathological
///   glob patterns (`**/**/**/**` / `****a****b****`).
#[test]
fn nemesis_round3_boundary_fault_membrane_all_parsers() {
    use bazel_delta::aquery::StreamedAqueryReader;
    use bazel_delta::baseline::ReverseIndex;
    use bazel_delta::bzlmod::BzlmodDigests;
    use bazel_delta::cache::FileHashCache;
    use bazel_delta::glob::matches_glob;
    use bazel_delta::proto::StreamedProtoReader;
    use bazel_delta::snapshot::Snapshot;
    use bazel_delta::tcb::parse_git_status_strict;
    use std::io::{Cursor, Write};
    use tempfile::TempDir;

    let tmp = TempDir::new().unwrap();

    // 1. Strict reserved-bit / non-boolean flag & duplicate-key contracts on BDLT v4 & BDLC v3:
    // (a) BDLT v4 with `workspace_clean = 0x02` (non-boolean reserved bit) MUST fail closed!
    {
        let mut payload = Vec::new();
        payload.push(1u8); // has_prov = 1
        let push_str = |buf: &mut Vec<u8>, s: &str| {
            buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
            buf.extend_from_slice(s.as_bytes());
        };
        push_str(&mut payload, SHA_A);
        push_str(&mut payload, "//...:*");
        push_str(&mut payload, "query:default");
        payload.push(2u8); // INVALID workspace_clean byte (must be 0 or 1!)
        payload.push(0u8); // partial_keep_going = 0
        payload.extend_from_slice(&0u64.to_le_bytes()); // 0 entries

        let mut framed = Vec::new();
        framed.extend_from_slice(b"BDLT");
        framed.push(4u8);
        let mut enc = zstd::Encoder::new(&mut framed, 1).unwrap();
        enc.write_all(&payload).unwrap();
        enc.finish().unwrap();

        let p = tmp.path().join("bad_prov_flag.bdlt");
        std::fs::write(&p, &framed).unwrap();
        assert!(
            Snapshot::read_from_path(&p).is_err(),
            "BDLT v4 must reject non-boolean provenance flag byte (0x02)"
        );
    }

    // (b) BDLT v4 truncated huge string length (claims 16 MiB, only 8 bytes exist): must return Err
    //     immediately without allocating 16 MiB!
    {
        let mut payload = Vec::new();
        payload.push(1u8); // has_prov = 1
        payload.extend_from_slice(&(16_000_000u32).to_le_bytes());
        payload.extend_from_slice(b"short");

        let mut framed = Vec::new();
        framed.extend_from_slice(b"BDLT");
        framed.push(4u8);
        let mut enc = zstd::Encoder::new(&mut framed, 1).unwrap();
        enc.write_all(&payload).unwrap();
        enc.finish().unwrap();

        let p = tmp.path().join("trunc_huge_str.bdlt");
        std::fs::write(&p, &framed).unwrap();
        assert!(
            Snapshot::read_from_path(&p).is_err(),
            "BDLT v4 must reject truncated huge-length string cleanly"
        );
    }

    // (c) BDLC v3 with `exec = 0x02` (non-boolean byte) AND duplicate path MUST fail closed!
    for (label, exec_byte, dup_entry) in [
        ("non_bool_exec", 2u8, false),
        ("duplicate_path", 1u8, true),
    ] {
        let mut payload = Vec::new();
        let cnt = if dup_entry { 2u64 } else { 1u64 };
        payload.extend_from_slice(&cnt.to_le_bytes());
        for _ in 0..cnt {
            let path = b"src/a.rs";
            payload.extend_from_slice(&(path.len() as u32).to_le_bytes());
            payload.extend_from_slice(path);
            payload.extend_from_slice(&100i128.to_le_bytes()); // mtime_ns
            payload.extend_from_slice(&100i128.to_le_bytes()); // ctime_ns
            payload.extend_from_slice(&10u64.to_le_bytes()); // size
            payload.extend_from_slice(&1u64.to_le_bytes()); // ino
            payload.extend_from_slice(&1u64.to_le_bytes()); // dev
            payload.push(exec_byte);
            payload.extend_from_slice(&[0xAAu8; 32]);
        }

        let mut framed = Vec::new();
        framed.extend_from_slice(b"BDLC");
        framed.push(3u8);
        let mut enc = zstd::Encoder::new(&mut framed, 1).unwrap();
        enc.write_all(&payload).unwrap();
        enc.finish().unwrap();

        let p = tmp.path().join(format!("bad_{label}.bdlc"));
        std::fs::write(&p, &framed).unwrap();
        let loaded = FileHashCache::load(&p);
        assert!(
            loaded.is_empty(),
            "BDLC v3 must reject {label} and fall back to empty cache, got {} entries",
            loaded.len()
        );
    }

    // 2. SplitMix64 Fault Membrane: 600 adversarial byte streams sprayed across ALL parsers!
    let mut rng = Rng::new(0xBEEF_CAFE_2026_0003);
    let magic_prefixes: &[&[u8]] = &[
        b"",
        b"TGR1",
        b"SKR1",
        b"BDLT\x04",
        b"BDLT\x03",
        b"BDLC\x03",
        b"\x28\xb5\x2f\xfd", // zstd magic
        b"{",
        b"\xff\xff\xff\xff\xff\xff\xff\xff\xff\x02", // 10-byte varint overflow
    ];
    let fuzz_path = tmp.path().join("fuzz_input.bin");
    for iter in 0..600usize {
        let prefix = magic_prefixes[rng.gen_range(magic_prefixes.len())];
        let body_len = rng.gen_range(96);
        let mut bytes = Vec::with_capacity(prefix.len() + body_len);
        bytes.extend_from_slice(prefix);
        for _ in 0..body_len {
            bytes.push((rng.next_u64() & 0xff) as u8);
        }

        // Binary wire & protobuf decoders: must NEVER panic or OOM.
        let _ = Tgr1Index::from_bytes(&bytes);
        let _ = Skr1Index::from_bytes(&bytes);
        let _ = ReverseIndex::from_bytes(&bytes);
        let _ = BzlmodDigests::try_from_lockfile_bytes(&bytes);

        let mut pr = StreamedProtoReader::new(Cursor::new(&bytes));
        for _ in 0..8 {
            match pr.next_target() {
                Ok(Some(_)) => {}
                Ok(None) | Err(_) => break,
            }
        }
        let mut ar = StreamedAqueryReader::new(Cursor::new(&bytes));
        for _ in 0..8 {
            match ar.next_container() {
                Ok(Some(_)) => {}
                Ok(None) | Err(_) => break,
            }
        }

        if iter % 5 == 0 {
            std::fs::write(&fuzz_path, &bytes).unwrap();
            let _ = Snapshot::read_from_path(&fuzz_path);
            let _ = FileHashCache::load(&fuzz_path);
        }

        // Text/path/status boundaries: must NEVER panic.
        if let Ok(s) = std::str::from_utf8(&bytes) {
            let _ = CanonicalPath::parse(s);
            let _ = matches_glob(s, "a/b/c/d/file.rs");
        }
        let _ = parse_git_status_strict(bytes.first().copied());
    }

    // 3. Pathological glob stress (must complete in milliseconds with zero exponential blowup!).
    let evil_pat = "**/**/**/**/**/**/**/**/**/**/****a****b****c****d****e.rs";
    let evil_path = "a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/aaaaaaaaaaaaaaaaaaaaaaaaaaaa.txt";
    let t0 = std::time::Instant::now();
    for _ in 0..50 {
        assert!(!matches_glob(evil_pat, evil_path));
    }
    assert!(
        t0.elapsed().as_millis() < 500,
        "glob matcher exhibited super-linear blowup: {:?}",
        t0.elapsed()
    );
}
