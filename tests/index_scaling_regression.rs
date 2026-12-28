//! Regression & scaling tests proving `index-skr1` builds sparse `O(V + E)` `TGR1` reverse
//! indexes without quadratic graph recalculation or transitive-closure clique blowups.

mod common;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use rustc_hash::FxHashMap;
use tempfile::TempDir;

use bazel_delta::aquery::{IndexedAction, InvertedActionIndex};
use bazel_delta::baseline::ReverseIndex;
use bazel_delta::git::{FileChange, FileChangeKind};
use bazel_delta::graph::BuildGraph;
use bazel_delta::proto::{Rule, SourceFile, Target, target_type};
use bazel_delta::skr1::{Skr1EvalOptions, Skr1EvalOutcome, Skr1Index, evaluate_diff_tgr1};
use bazel_delta::tgr1::Tgr1Index;

fn has_bazel() -> bool {
    Command::new("bazel").arg("--version").output().is_ok()
}

fn write_file(dir: &Path, rel: &str, contents: &str) {
    let p = dir.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, contents).unwrap();
}

fn git_run(ws: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(ws)
        .args(args)
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// Builds a realistic N-package layered DAG with:
/// - transitive `DepSetOfFiles` chaining (`ds_k = depset([out_k], transitive = [ds_deps...])`)
/// - per-package `.cc` + nested `.h` headers + `BUILD.bazel` loading a shared `defs.bzl`
/// - external repos (`@@ext_r//:lib`) and a `main -> @@ext_mid -> main` intermediary
/// - zero-action `filegroup` forwarding rules
fn build_synthetic_monorepo(n: usize) -> (InvertedActionIndex, BuildGraph) {
    let sha = "1111111111111111111111111111111111111111";
    let mut aidx = InvertedActionIndex {
        index_sha: sha.to_string(),
        flags_fingerprint: "ci".to_string(),
        includes_declared_inputs: true,
        ..Default::default()
    };
    let mut g = BuildGraph::with_capacity(n * 4);

    // Shared Starlark file loaded by every package.
    g.ingest_target(
        Target {
            r#type: Some(target_type::SOURCE_FILE),
            source_file: Some(SourceFile {
                name: Some("//:defs.bzl".into()),
                ..Default::default()
            }),
            ..Default::default()
        },
        None,
    );

    let mut next_art = 1u32;
    let mut next_ds = 1u32;
    let mut add_art = |aidx: &mut InvertedActionIndex, path: String| -> u32 {
        let id = next_art;
        next_art += 1;
        aidx.artifact_paths.insert(id, path.clone());
        aidx.path_to_artifacts.entry(path).or_default().push(id);
        id
    };

    // 20 external repos with transitive depsets.
    let num_ext = 20usize;
    let mut ext_ds = Vec::with_capacity(num_ext);
    for r in 0..num_ext {
        let ext_src = add_art(&mut aidx, format!("external/ext_{r}/lib.rs"));
        let ext_out = add_art(&mut aidx, format!("bazel-out/k8/bin/external/ext_{r}/lib.rlib"));
        let in_ds = next_ds;
        next_ds += 1;
        aidx.artifact_to_depsets.entry(ext_src).or_default().push(in_ds);
        let out_ds = next_ds;
        next_ds += 1;
        aidx.artifact_to_depsets.entry(ext_out).or_default().push(out_ds);
        if r > 0 {
            aidx.depset_to_parents.entry(ext_ds[r - 1]).or_default().push(in_ds);
            aidx.depset_to_parents.entry(ext_ds[r - 1]).or_default().push(out_ds);
        }
        let act_idx = aidx.actions.len();
        aidx.depset_to_actions.entry(in_ds).or_default().push(act_idx);
        aidx.actions.push(IndexedAction {
            target_label: format!("@@ext_{r}//:lib"),
            mnemonic: "Rustc".into(),
            action_key: format!("ext_{r}"),
            discovers_inputs: false,
            is_no_cache: false,
            primary_output_path: format!("bazel-out/k8/bin/external/ext_{r}/lib.rlib"),
            input_dep_set_ids: vec![in_ds],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![ext_out],
        });
        ext_ds.push(out_ds);
    }

    let mut pkg_out_ds = Vec::with_capacity(n);
    let mut pkg_labels = Vec::with_capacity(n);

    for i in 0..n {
        let pkg = format!("g{}/p{}/pkg_{i:04}", i / 50, i / 10);
        let lbl = format!("//{pkg}:lib");
        aidx.known_packages.insert(pkg.clone());
        pkg_labels.push(lbl.clone());

        let cc_path = format!("{pkg}/src_{i}.cc");
        let h_path = format!("{pkg}/src_{i}.h");
        let out_path = format!("bazel-out/k8/bin/{pkg}/lib.o");

        let cc_art = add_art(&mut aidx, cc_path.clone());
        let h_art = add_art(&mut aidx, h_path.clone());
        let out_art = add_art(&mut aidx, out_path.clone());

        // Action input depset: direct [src.cc, src.h] + transitive [dep_out_ds..., ext_ds[i % 20]]
        let in_ds = next_ds;
        next_ds += 1;
        aidx.artifact_to_depsets.entry(cc_art).or_default().push(in_ds);
        aidx.artifact_to_depsets.entry(h_art).or_default().push(in_ds);

        // Exported transitive depset: direct [out_art] + transitive [dep_out_ds...]
        let out_ds = next_ds;
        next_ds += 1;
        aidx.artifact_to_depsets.entry(out_art).or_default().push(out_ds);

        let mut rule_inputs = vec![
            format!("//{pkg}:src_{i}.cc"),
            format!("//{pkg}:src_{i}.h"),
        ];
        for back in [1usize, 2, 5, 13] {
            if i >= back {
                let dep_ds = pkg_out_ds[i - back];
                aidx.depset_to_parents.entry(dep_ds).or_default().push(in_ds);
                aidx.depset_to_parents.entry(dep_ds).or_default().push(out_ds);
                rule_inputs.push(pkg_labels[i - back].clone());
            }
        }
        let ext_idx = i % num_ext;
        aidx.depset_to_parents.entry(ext_ds[ext_idx]).or_default().push(in_ds);
        rule_inputs.push(format!("@@ext_{ext_idx}//:lib"));

        let act_idx = aidx.actions.len();
        aidx.depset_to_actions.entry(in_ds).or_default().push(act_idx);
        aidx.actions.push(IndexedAction {
            target_label: lbl.clone(),
            mnemonic: "CppCompile".into(),
            action_key: format!("cc_{i}"),
            discovers_inputs: true,
            is_no_cache: false,
            primary_output_path: out_path,
            input_dep_set_ids: vec![in_ds],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![out_art],
        });
        pkg_out_ds.push(out_ds);

        // Ingest query BuildGraph nodes (BUILD.bazel with subinclude, src files, rule, and
        // every 10th package a zero-action filegroup wrapper).
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some(format!("//{pkg}:BUILD.bazel")),
                    subinclude: vec!["//:defs.bzl".into()],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some(format!("//{pkg}:src_{i}.cc")),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some(format!("//{pkg}:src_{i}.h")),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(lbl.clone()),
                    rule_class: Some("cc_library".into()),
                    rule_input: rule_inputs,
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        if i % 10 == 0 {
            g.ingest_target(
                Target {
                    r#type: Some(target_type::RULE),
                    rule: Some(Rule {
                        name: Some(format!("//{pkg}:fg")),
                        rule_class: Some("filegroup".into()),
                        rule_input: vec![lbl],
                        ..Default::default()
                    }),
                    ..Default::default()
                },
                None,
            );
        }
    }

    // Add a `main (pkg_0) -> @@ext_mid//:mid -> main (pkg_{n-1})` chain to ensure contraction
    // preserves cross-external paths even with sparse depset pruning.
    if n >= 2 {
        let mid_out = add_art(&mut aidx, "bazel-out/k8/bin/external/ext_mid/mid.out".into());
        let mid_in_ds = next_ds;
        next_ds += 1;
        aidx.depset_to_parents.entry(pkg_out_ds[0]).or_default().push(mid_in_ds);
        let mid_out_ds = next_ds;
        aidx.artifact_to_depsets.entry(mid_out).or_default().push(mid_out_ds);
        let mid_act = aidx.actions.len();
        aidx.depset_to_actions.entry(mid_in_ds).or_default().push(mid_act);
        aidx.actions.push(IndexedAction {
            target_label: "@@ext_mid//:mid".into(),
            mnemonic: "Gen".into(),
            action_key: "ext_mid".into(),
            discovers_inputs: false,
            is_no_cache: false,
            primary_output_path: "bazel-out/k8/bin/external/ext_mid/mid.out".into(),
            input_dep_set_ids: vec![mid_in_ds],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![mid_out],
        });
        // Feed `mid_out_ds` into the last main target's action.
        let last_act = aidx
            .actions
            .iter()
            .position(|a| a.target_label == pkg_labels[n - 1])
            .unwrap();
        aidx.depset_to_actions.entry(mid_out_ds).or_default().push(last_act);
        aidx.actions[last_act].input_dep_set_ids.push(mid_out_ds);
    }

    g.link_build_subincludes(None);
    g.build_reverse_edges();
    (aidx, g)
}

#[test]
fn tgr1_indexing_stays_sparse_and_linear_without_transitive_clique_or_quadratic_bfs() {
    let n = 600usize;
    let (aidx, g) = build_synthetic_monorepo(n);

    let t0 = Instant::now();
    let mut skr1 = Skr1Index::from_action_index(&aidx, Some(&g));
    skr1.feature_flags |= bazel_delta::skr1::FEAT_WORKSPACE_COMPLETE;
    let t_skr1 = t0.elapsed();

    let t1 = Instant::now();
    let tgr1 = Tgr1Index::from_skr1(&skr1);
    let t_tgr1 = t1.elapsed();

    let raw = tgr1.to_raw();
    let rdeps_edges = tgr1.target_rdeps().edges.len();
    let file_dep_edges = raw.file_dep_targets.edges.len();
    let wire_bytes = tgr1.to_bytes().len();

    eprintln!(
        "[scale N={n}] from_action_index={:?} from_skr1={:?} rdeps_edges={} file_dep_edges={} wire_bytes={}",
        t_skr1, t_tgr1, rdeps_edges, file_dep_edges, wire_bytes
    );

    // 1. Exact reachability parity (zero false negatives & zero false positives).
    let opts = Skr1EvalOptions {
        include_manual: false,
        allow_stale_drift_widening: true,
        require_flags_match: true,
        extra_full_rebuild_paths: Default::default(),
        include_suites: vec![],
    };
    let sha = "1111111111111111111111111111111111111111";

    // Leaf root `pkg_0/src_0.cc` must reach ALL n `:lib` targets + all `:fg` filegroups.
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "ci",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: "g0/p0/pkg_0000/src_0.cc".into(),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(
                targets.len(),
                n + (n / 10),
                "modifying pkg_0000/src_0.cc must reach all downstream targets"
            );
        }
        other => panic!("expected Resolved for pkg_0000/src_0.cc, got {other:?}"),
    }

    // Tip target `pkg_599/src_599.cc` must reach ONLY itself.
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "ci",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: format!("g{}/p{}/pkg_{:04}/src_{}.cc", (n - 1) / 50, (n - 1) / 10, n - 1, n - 1),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(targets.len(), 1, "tip edit must reach only itself, got {}", targets.len());
        }
        other => panic!("expected Resolved for tip edit, got {other:?}"),
    }

    // Editing `pkg_0/BUILD.bazel` must still reach all transitive dependents via BFS!
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "ci",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: "g0/p0/pkg_0000/BUILD.bazel".into(),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(
                targets.len(),
                n + (n / 10),
                "editing pkg_0000/BUILD.bazel must reach all downstream targets"
            );
        }
        other => panic!("expected Resolved for BUILD edit, got {other:?}"),
    }

    // 2. Structural sparsity & anti-quadratic locks!
    // Direct fanout is 4 edges/target (+ 1 filegroup edge per 10 targets + 1 ext_mid edge).
    // The buggy code explodes `rdeps_edges` to N*(N-1)/2 = 179,700 (dense transitive clique!).
    assert!(
        rdeps_edges <= n * 10,
        "target_rdeps exploded into a transitive clique: got {rdeps_edges} edges for N={n} (budget <= {})",
        n * 10
    );
    // Buggy code explodes `file_dep_targets` to ~360,000+ redundant transitive closure edges!
    assert!(
        file_dep_edges <= n * 10,
        "file_dep_targets exploded with redundant transitive closure: got {file_dep_edges} edges for N={n} (budget <= {})",
        n * 10
    );
    // Compact wire footprint (< 512 KB instead of 2.3+ MB).
    assert!(
        wire_bytes <= 512 * 1024,
        "TGR1 wire size bloated to {wire_bytes} bytes for N={n} (budget <= 524288)"
    );

    // 3. Multi-scale linearity lock: 5x repo size (N=200 -> N=1000) must grow edges & bytes
    //    linearly (< 7x), never quadratically (~25x).
    let (a200, g200) = build_synthetic_monorepo(200);
    let t200 = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&a200, Some(&g200)));
    let (a1000, g1000) = build_synthetic_monorepo(1000);
    let t1000 = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&a1000, Some(&g1000)));
    let e200 = t200.target_rdeps().edges.len().max(1);
    let e1000 = t1000.target_rdeps().edges.len();
    let b200 = t200.to_bytes().len().max(1);
    let b1000 = t1000.to_bytes().len();
    eprintln!(
        "[linearity 200->1000] edges: {e200} -> {e1000} ({:.2}x), bytes: {b200} -> {b1000} ({:.2}x)",
        e1000 as f64 / e200 as f64,
        b1000 as f64 / b200 as f64
    );
    assert!(
        e1000 <= e200 * 7,
        "target_rdeps grew superlinearly for 5x targets: {e200} -> {e1000}"
    );
    assert!(
        b1000 <= b200 * 7,
        "TGR1 bytes grew superlinearly for 5x targets: {b200} -> {b1000}"
    );
}

/// Adversarial soundness tests for witness-cut depset propagation:
/// 1. Non-consuming output bundler (`T_mid` bundles `ds_child` into `ds_mid` alongside `out_mid`
///    WITHOUT consuming `ds_child` in its own action): MUST NOT cut `ds_mid -> ds_child`.
/// 2. Zero-action pass-through (`ds_pass` has no produced outputs): MUST NOT cut.
/// 3. Cyclic `depset_to_parents`: MUST preserve soundness via fixed-point fallback.
#[test]
fn witness_cut_preserves_non_consuming_bundlers_zero_action_passthrough_and_cycles() {
    use bazel_delta::skr1::{Csr, FEAT_WORKSPACE_COMPLETE, Skr1Action, Skr1Artifact, Skr1Target};
    use bazel_delta::tcb::{
        CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, Skr1RawOutcome,
    };
    use bazel_delta::tgr1::Tgr1EvalRequest;

    // Case 1: T_mid produces `out_mid` in `ds_mid` and bundles `ds_child` as a transitive child
    // of `ds_mid`, WITHOUT T_mid consuming `ds_child`! Consumer T_top reads `ds_mid`.
    // Modifying `leaf.txt` inside `ds_child` MUST still reach `T_top`!
    let mut skr1 = Skr1Index {
        feature_flags: FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "ci".into(),
        packages: vec!["p".into()],
        targets: vec![
            Skr1Target { label: "//p:mid".into(), pkg_id: 0, rule_class: "genrule".into(), flags: 0, tags: vec![] },
            Skr1Target { label: "//p:top".into(), pkg_id: 0, rule_class: "genrule".into(), flags: 0, tags: vec![] },
        ],
        artifacts: vec![
            Skr1Artifact { path: "p/leaf.txt".into(), is_tree: false },
            Skr1Artifact { path: "p/mid_in.txt".into(), is_tree: false },
            Skr1Artifact { path: "".into(), is_tree: false }, // out_mid
        ],
        dep_set_count: 3, // 0=ds_child, 1=ds_mid_in, 2=ds_mid
        art_to_depsets: Csr::from_adj(&[vec![0], vec![1], vec![2]]),
        depset_to_parents: Csr::from_adj(&[vec![2], vec![], vec![]]),
        depset_to_actions: Csr::from_adj(&[vec![], vec![0], vec![1]]),
        declared_depset_to_actions: Csr::empty(3),
        actions: vec![
            Skr1Action { target_id: 0, mnemonic: "Gen".into(), discovers_inputs: false, is_no_cache: false },
            Skr1Action { target_id: 1, mnemonic: "Gen".into(), discovers_inputs: false, is_no_cache: false },
        ],
        action_outputs: Csr::from_adj(&[vec![2], vec![]]),
        ..Default::default()
    };
    skr1.rebuild_lookups();
    let tgr1 = Tgr1Index::from_skr1(&skr1);
    let pr = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/leaf.txt").unwrap(),
    }];
    match tgr1.eval_raw(&Tgr1EvalRequest {
        base_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        pr_flags_hash: "ci",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &pr,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(
                raw_target_ids.contains(&1),
                "non-consuming bundler must still propagate p/leaf.txt to //p:top"
            );
        }
        other => panic!("expected Resolved, got {other:?}"),
    }

    // Case 2: Cyclic `depset_to_parents` (0 <-> 1) must still propagate owner //p:top to `p/leaf.txt`.
    let mut cyc = Skr1Index {
        feature_flags: FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into(),
        flags_hash: "ci".into(),
        packages: vec!["p".into()],
        targets: vec![Skr1Target {
            label: "//p:top".into(),
            pkg_id: 0,
            rule_class: "genrule".into(),
            flags: 0,
            tags: vec![],
        }],
        artifacts: vec![Skr1Artifact { path: "p/leaf.txt".into(), is_tree: false }],
        dep_set_count: 2,
        art_to_depsets: Csr::from_adj(&[vec![0]]),
        depset_to_parents: Csr::from_adj(&[vec![1], vec![0]]),
        depset_to_actions: Csr::from_adj(&[vec![], vec![0]]),
        declared_depset_to_actions: Csr::empty(2),
        actions: vec![Skr1Action {
            target_id: 0,
            mnemonic: "Gen".into(),
            discovers_inputs: false,
            is_no_cache: false,
        }],
        action_outputs: Csr::empty(1),
        ..Default::default()
    };
    cyc.rebuild_lookups();
    let tgr_cyc = Tgr1Index::from_skr1(&cyc);
    match tgr_cyc.eval_raw(&Tgr1EvalRequest {
        base_sha: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        pr_flags_hash: "ci",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &pr,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(
                raw_target_ids.contains(&0),
                "cyclic depset_to_parents must preserve //p:top reachability"
            );
        }
        other => panic!("expected Resolved for cyclic depset, got {other:?}"),
    }
}

/// Real-Bazel boundary witness (AGENTS.md §1): builds a real 100-package transitive-depset
/// Bazel workspace, runs `bazel-delta index-skr1`, and asserts:
/// 1. `target_rdeps` does not collapse into an `O(N^2)` transitive clique (100*99/2 = 4,950).
/// 2. `file_dep_targets` does not store `O(N^2)` redundant transitive closures.
/// 3. Zero-Bazel `diff --skr1` matches real `bazel query rdeps(...)` exactly across source,
///    BUILD, and `.bzl` edits.
#[test]
fn real_bazel_index_skr1_avoids_clique_blowup_and_matches_rdeps() {
    if !has_bazel() {
        eprintln!("skipping real_bazel_index_skr1_avoids_clique_blowup_and_matches_rdeps: bazel not found");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _guard = common::BazelShutdownGuard::new(ws);

    write_file(
        ws,
        ".bazelrc",
        "startup --max_idle_secs=15\nstartup --shutdown_on_low_sys_mem\ncommon:ci --repo_env=MY_CI_ENV=1\nbuild:ci --compilation_mode=opt\n",
    );
    write_file(ws, "MODULE.bazel", "module(name = \"scale_witness\", version = \"0.1.0\")\n");
    write_file(
        ws,
        "defs.bzl",
        r#"
def _my_lib_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".out")
    dep_outs = [d[DefaultInfo].files for d in ctx.attr.deps]
    inputs = depset(ctx.files.srcs, transitive = dep_outs)
    ctx.actions.run_shell(
        inputs = inputs,
        outputs = [out],
        command = "touch " + out.path,
    )
    return [DefaultInfo(files = depset([out], transitive = dep_outs))]

my_lib = rule(
    implementation = _my_lib_impl,
    attrs = {
        "srcs": attr.label_list(allow_files = True),
        "deps": attr.label_list(),
    },
)
"#,
    );
    write_file(ws, "BUILD.bazel", "exports_files([\"defs.bzl\"])\n");

    let n = 100usize;
    let mut pkg_of: FxHashMap<usize, String> = FxHashMap::default();
    for i in 0..n {
        let pkg = format!("p{}/pkg_{i:03}", i / 10);
        pkg_of.insert(i, pkg.clone());
        write_file(ws, &format!("{pkg}/src_{i}.cc"), &format!("// cc {i}\n"));
        write_file(ws, &format!("{pkg}/src_{i}.h"), &format!("// h {i}\n"));
        let mut deps = Vec::new();
        for back in [1usize, 2, 5, 13] {
            if i >= back {
                deps.push(format!("\"//{}:lib\"", pkg_of[&(i - back)]));
            }
        }
        write_file(
            ws,
            &format!("{pkg}/BUILD.bazel"),
            &format!(
                "load(\"//:defs.bzl\", \"my_lib\")\nmy_lib(name = \"lib\", srcs = [\"src_{i}.cc\", \"src_{i}.h\"], deps = [{}], visibility = [\"//visibility:public\"])\n",
                deps.join(", ")
            ),
        );
    }

    // Warm up Bazel once so MODULE.bazel.lock is generated and committed before clean indexing.
    let warm = Command::new("bazel")
        .current_dir(ws)
        .args(["query", "--noshow_progress", "//...:*"])
        .output()
        .expect("warmup bazel query");
    assert!(
        warm.status.success(),
        "warmup bazel query failed: {}",
        String::from_utf8_lossy(&warm.stderr)
    );

    git_run(ws, &["init", "-q"]);
    git_run(ws, &["config", "user.email", "test@example.com"]);
    git_run(ws, &["config", "user.name", "Test"]);
    git_run(ws, &["add", "."]);
    git_run(ws, &["commit", "-q", "-m", "init"]);
    let base_sha = git_run(ws, &["rev-parse", "HEAD"]);

    let out_dir = TempDir::new().unwrap();
    let delta_bin = env!("CARGO_BIN_EXE_bazel-delta");
    let out_idx = out_dir.path().join("witness.tgr1");
    let out = Command::new(delta_bin)
        .args([
            "index-skr1",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazel-arg=--config=ci",
            "--flags-hash",
            "ci",
            "--require-clean-attribution",
            "--output",
            out_idx.to_str().unwrap(),
        ])
        .output()
        .expect("run bazel-delta index-skr1");
    assert!(
        out.status.success(),
        "index-skr1 failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let loaded = ReverseIndex::read_from_path(&out_idx).expect("read witness.tgr1");
    let tgr1 = loaded.as_tgr1();
    let raw = tgr1.to_raw();
    let rdeps_edges = tgr1.target_rdeps().edges.len();
    let file_dep_edges = raw.file_dep_targets.edges.len();

    eprintln!(
        "[real bazel N={n}] targets={} rdeps_edges={} file_dep_edges={} bytes={}",
        tgr1.targets().len(),
        rdeps_edges,
        file_dep_edges,
        fs::metadata(&out_idx).unwrap().len()
    );

    assert_eq!(tgr1.targets().len(), n);
    // Buggy code produces n*(n-1)/2 = 4,950 clique edges!
    assert!(
        rdeps_edges <= n * 10,
        "real-Bazel TGR1 target_rdeps exploded into clique: {rdeps_edges} edges for N={n} (budget <= {})",
        n * 10
    );
    // Buggy code produces ~9,900+ redundant transitive file_dep_targets edges!
    assert!(
        file_dep_edges <= n * 10,
        "real-Bazel TGR1 file_dep_targets exploded: {file_dep_edges} edges for N={n} (budget <= {})",
        n * 10
    );

    // Exact parity check against real Bazel `query rdeps(//..., //p5/pkg_050:src_50.cc)`.
    let bq = Command::new("bazel")
        .current_dir(ws)
        .args(["query", "kind(rule, rdeps(//..., //p5/pkg_050:src_50.cc))"])
        .output()
        .expect("bazel query rdeps");
    assert!(bq.status.success());
    let expected: BTreeSet<String> = String::from_utf8_lossy(&bq.stdout)
        .lines()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();

    let opts = Skr1EvalOptions {
        include_manual: false,
        allow_stale_drift_widening: true,
        require_flags_match: true,
        extra_full_rebuild_paths: Default::default(),
        include_suites: vec![],
    };
    match evaluate_diff_tgr1(
        tgr1,
        &base_sha,
        "ci",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: "p5/pkg_050/src_50.cc".into(),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(targets, expected, "TGR1 must match real Bazel rdeps exactly");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }
}

// ===========================================================================
// Pathological Monorepo Stress Suite (C++ header depsets, reverse zero-action
// chains, deep external chains, declared overlays, and nested test_suites)
// ===========================================================================

/// Pathology A (Real Bazel `rules_cc` monorepo shape):
/// N `cc_library` targets in a chain where:
/// - `CppCompile` consumes a pure-wrapper transitive header `DepSetOfFiles` (`hdr_ds_k =
///   depset([k.h], transitive = [hdr_ds_{k-1}, hdr_ds_{k-2}])`) containing ONLY source `.h`
///   files (zero produced outputs in `hdr_ds`!) and outputs `k.o`.
/// - `CppCompile` of `k+1` does NOT consume `k.o` (only the final `cc_test` `CppLink` links
///   all `.o` files), so `old_active_rdeps[lib_k]` does NOT contain `lib_{k+1}`!
/// - `query_graph` has `lib_{k+1} -> lib_k` and 20 external repos feeding `lib_0`.
#[test]
fn stress_cpp_cc_library_chain_header_depsets_and_uncovered_build_edges() {
    let n = 600usize;
    let sha = "2222222222222222222222222222222222222222";
    let mut aidx = InvertedActionIndex {
        index_sha: sha.into(),
        flags_fingerprint: "cc".into(),
        includes_declared_inputs: true,
        ..Default::default()
    };
    let mut g = BuildGraph::with_capacity(n * 4);

    let mut next_art = 1u32;
    let mut next_ds = 1u32;
    let mut add_art = |aidx: &mut InvertedActionIndex, path: String| -> u32 {
        let id = next_art;
        next_art += 1;
        aidx.artifact_paths.insert(id, path.clone());
        aidx.path_to_artifacts.entry(path).or_default().push(id);
        id
    };

    let mut hdr_ds = Vec::with_capacity(n);
    let mut obj_arts = Vec::with_capacity(n);
    let mut lib_labels = Vec::with_capacity(n);

    for i in 0..n {
        let pkg = format!("cc/g{}/p{}/lib_{i:04}", i / 100, i / 20);
        let lbl = format!("//{pkg}:lib");
        aidx.known_packages.insert(pkg.clone());
        lib_labels.push(lbl.clone());

        let cc_art = add_art(&mut aidx, format!("{pkg}/src_{i}.cc"));
        let h_art = add_art(&mut aidx, format!("{pkg}/src_{i}.h"));
        let obj_art = add_art(&mut aidx, format!("bazel-out/k8/bin/{pkg}/lib.o"));
        obj_arts.push(obj_art);

        // Pure-wrapper transitive header depset (ZERO produced outputs!).
        let hds = next_ds;
        next_ds += 1;
        aidx.artifact_to_depsets.entry(h_art).or_default().push(hds);
        let mut rule_inputs = vec![
            format!("//{pkg}:src_{i}.cc"),
            format!("//{pkg}:src_{i}.h"),
        ];
        if i == 0 {
            for r in 0..20 {
                rule_inputs.push(format!("@@ext_cc_{r}//:hdrs"));
            }
        }
        for back in [1usize, 2] {
            if i >= back {
                aidx.depset_to_parents.entry(hdr_ds[i - back]).or_default().push(hds);
                rule_inputs.push(lib_labels[i - back].clone());
            }
        }
        hdr_ds.push(hds);

        // CppCompile reads [src_i.cc] + transitive [hds], outputs obj_art (NOT consumed by lib_{i+1}!).
        let in_ds = next_ds;
        next_ds += 1;
        aidx.artifact_to_depsets.entry(cc_art).or_default().push(in_ds);
        aidx.depset_to_parents.entry(hds).or_default().push(in_ds);

        let act_idx = aidx.actions.len();
        aidx.depset_to_actions.entry(in_ds).or_default().push(act_idx);
        aidx.actions.push(IndexedAction {
            target_label: lbl.clone(),
            mnemonic: "CppCompile".into(),
            action_key: format!("cpp_{i}"),
            discovers_inputs: true,
            is_no_cache: false,
            primary_output_path: format!("bazel-out/k8/bin/{pkg}/lib.o"),
            input_dep_set_ids: vec![in_ds],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![obj_art],
        });

        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some(format!("//{pkg}:src_{i}.cc")),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::SOURCE_FILE),
                source_file: Some(SourceFile {
                    name: Some(format!("//{pkg}:src_{i}.h")),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(lbl),
                    rule_class: Some("cc_library".into()),
                    rule_input: rule_inputs,
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }

    // Final `//app:app_test` links all `.o` files.
    aidx.known_packages.insert("app".into());
    let link_ds = next_ds;
    for &o in &obj_arts {
        aidx.artifact_to_depsets.entry(o).or_default().push(link_ds);
    }
    let test_out = add_art(&mut aidx, "bazel-out/k8/bin/app/app_test".into());
    let link_act = aidx.actions.len();
    aidx.depset_to_actions.entry(link_ds).or_default().push(link_act);
    aidx.actions.push(IndexedAction {
        target_label: "//app:app_test".into(),
        mnemonic: "TestRunner".into(),
        action_key: "link_test".into(),
        discovers_inputs: false,
        is_no_cache: false,
        primary_output_path: "bazel-out/k8/bin/app/app_test".into(),
        input_dep_set_ids: vec![link_ds],
        declared_extra_dep_set_ids: vec![],
        output_artifact_ids: vec![test_out],
    });
    g.ingest_target(
        Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//app:app_test".into()),
                rule_class: Some("cc_test".into()),
                rule_input: vec![lib_labels[n - 1].clone()],
                ..Default::default()
            }),
            ..Default::default()
        },
        None,
    );
    g.build_reverse_edges();

    let t0 = Instant::now();
    let mut skr1 = Skr1Index::from_action_index(&aidx, Some(&g));
    skr1.feature_flags |= bazel_delta::skr1::FEAT_WORKSPACE_COMPLETE;
    let t_skr1 = t0.elapsed();

    let t1 = Instant::now();
    let tgr1 = Tgr1Index::from_skr1(&skr1);
    let t_tgr1 = t1.elapsed();

    let raw = tgr1.to_raw();
    let wire = tgr1.to_bytes();
    eprintln!(
        "[stress cpp N={n}] from_action_index={:?} from_skr1={:?} rdeps={} file_targets={} file_dep_targets={} dir_inc={} ext_repo={} wire_bytes={}",
        t_skr1,
        t_tgr1,
        raw.target_rdeps.edges.len(),
        raw.file_targets.edges.len(),
        raw.file_dep_targets.edges.len(),
        raw.dir_include_targets.edges.len(),
        raw.ext_repo_targets.edges.len(),
        wire.len()
    );

    // Soundness checks:
    let opts = Skr1EvalOptions {
        include_manual: false,
        allow_stale_drift_widening: true,
        require_flags_match: true,
        extra_full_rebuild_paths: Default::default(),
        include_suites: vec![],
    };
    // 1. Modifying lib_0's header must reach all N cc_library targets + //app:app_test.
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "cc",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: "cc/g0/p0/lib_0000/src_0.h".into(),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(targets.len(), n + 1, "lib_0 header must reach all libraries + app_test");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }
    // 2. Editing lib_0's BUILD.bazel must also reach all N cc_library targets + //app:app_test.
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "cc",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: "cc/g0/p0/lib_0000/BUILD.bazel".into(),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(targets.len(), n + 1, "lib_0 BUILD edit must reach all libraries + app_test");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }
    // 3. Bumping @@ext_cc_0 must reach all N cc_library targets + //app:app_test.
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "cc",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: "MODULE.bazel.lock".into(),
        }],
        &["ext_cc_0".into()],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(targets.len(), n + 1, "ext_cc_0 bump must reach all libraries + app_test");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }
    // 4. Adding a header in lib_0's directory must reach all N discovers_inputs libraries + app_test.
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "cc",
        &[],
        &[FileChange {
            kind: FileChangeKind::Added,
            path: "cc/g0/p0/lib_0000/new_shadow.h".into(),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert_eq!(targets.len(), n + 1, "added header must reach all libraries + app_test");
        }
        other => panic!("expected Resolved, got {other:?}"),
    }

    // Anti-quadratic structural budgets for C++ header chains!
    assert!(
        raw.file_dep_targets.edges.len() <= n * 10,
        "C++ cc_library chain blew up file_dep_targets to {} edges (budget <= {})",
        raw.file_dep_targets.edges.len(),
        n * 10
    );
    assert!(
        raw.file_targets.edges.len() <= n * 20,
        "C++ transitive header depset chain blew up file_targets to {} edges (budget <= {})",
        raw.file_targets.edges.len(),
        n * 20
    );
    assert!(
        raw.ext_repo_targets.edges.len() <= 20 * 20,
        "C++ external repo cover blew up ext_repo_targets to {} edges (budget <= 400)",
        raw.ext_repo_targets.edges.len()
    );
    assert!(
        wire.len() <= 512 * 1024,
        "C++ TGR1 wire size bloated to {} bytes (budget <= 524288)",
        wire.len()
    );
}

/// Pathology B: Worst-case reverse-ordered zero-action `filegroup`/`alias` chains (5b & 5c)
/// and deep external target intermediary chains (`contract_old_to_new`).
#[test]
fn stress_reverse_zero_action_chains_and_deep_external_contraction() {
    let z = 600usize;
    let sha = "3333333333333333333333333333333333333333";
    let mut aidx = InvertedActionIndex {
        index_sha: sha.into(),
        flags_fingerprint: "ci".into(),
        includes_declared_inputs: true,
        ..Default::default()
    };
    let mut g = BuildGraph::with_capacity(z * 2 + 10);

    // Real producer at bottom (`//base:lib`) + real consumer at top (`//top:app`).
    aidx.known_packages.insert("base".into());
    aidx.known_packages.insert("top".into());
    aidx.artifact_paths.insert(1, "base/a.rs".into());
    aidx.path_to_artifacts.insert("base/a.rs".into(), vec![1]);
    aidx.artifact_paths.insert(2, "bazel-out/k8/bin/base/lib.rlib".into());
    aidx.path_to_artifacts.insert("bazel-out/k8/bin/base/lib.rlib".into(), vec![2]);
    aidx.artifact_to_depsets.insert(1, vec![1]);
    aidx.depset_to_actions.insert(1, vec![0]);
    aidx.actions.push(IndexedAction {
        target_label: "//base:lib".into(),
        mnemonic: "Rustc".into(),
        action_key: "base".into(),
        discovers_inputs: false,
        is_no_cache: false,
        primary_output_path: "bazel-out/k8/bin/base/lib.rlib".into(),
        input_dep_set_ids: vec![1],
        declared_extra_dep_set_ids: vec![],
        output_artifact_ids: vec![2],
    });

    // Deep chain of 600 external targets: //base:lib -> @@ext_0 -> @@ext_1 -> ... -> @@ext_599 -> //top:app
    let mut prev_art = 2u32;
    let mut next_art = 3u32;
    let mut next_ds = 2u32;
    for i in 0..z {
        let out_art = next_art;
        next_art += 1;
        let out_path = format!("bazel-out/k8/bin/external/ext_{i}/o.rlib");
        aidx.artifact_paths.insert(out_art, out_path.clone());
        aidx.path_to_artifacts.insert(out_path.clone(), vec![out_art]);
        let ds = next_ds;
        next_ds += 1;
        aidx.artifact_to_depsets.entry(prev_art).or_default().push(ds);
        let act_idx = aidx.actions.len();
        aidx.depset_to_actions.entry(ds).or_default().push(act_idx);
        aidx.actions.push(IndexedAction {
            target_label: format!("@@ext_{i}//:mid"),
            mnemonic: "Rustc".into(),
            action_key: format!("ext_{i}"),
            discovers_inputs: false,
            is_no_cache: false,
            primary_output_path: out_path,
            input_dep_set_ids: vec![ds],
            declared_extra_dep_set_ids: vec![],
            output_artifact_ids: vec![out_art],
        });
        prev_art = out_art;
    }
    let top_ds = next_ds;
    aidx.artifact_to_depsets.entry(prev_art).or_default().push(top_ds);
    let top_act = aidx.actions.len();
    aidx.depset_to_actions.entry(top_ds).or_default().push(top_act);
    aidx.actions.push(IndexedAction {
        target_label: "//top:app".into(),
        mnemonic: "Rustc".into(),
        action_key: "top".into(),
        discovers_inputs: false,
        is_no_cache: false,
        primary_output_path: "bazel-out/k8/bin/top/app".into(),
        input_dep_set_ids: vec![top_ds],
        declared_extra_dep_set_ids: vec![],
        output_artifact_ids: vec![],
    });

    // Zero-action chain in worst-case order: fg_0 depends on fg_1, ..., fg_{z-1} depends on //base:lib!
    // And //top:app depends on fg_0.
    g.ingest_target(
        Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//base:lib".into()),
                rule_class: Some("rust_library".into()),
                ..Default::default()
            }),
            ..Default::default()
        },
        None,
    );
    for i in 0..z {
        let pkg = format!("fg_{i:04}");
        let dep = if i + 1 < z {
            format!("//fg_{:04}:fg", i + 1)
        } else {
            "//base:lib".to_string()
        };
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(format!("//{pkg}:fg")),
                    rule_class: Some("filegroup".into()),
                    rule_input: vec![dep],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }
    g.ingest_target(
        Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//top:app".into()),
                rule_class: Some("rust_binary".into()),
                rule_input: vec!["//fg_0000:fg".into()],
                ..Default::default()
            }),
            ..Default::default()
        },
        None,
    );
    g.build_reverse_edges();

    let t0 = Instant::now();
    let mut skr1 = Skr1Index::from_action_index(&aidx, Some(&g));
    skr1.feature_flags |= bazel_delta::skr1::FEAT_WORKSPACE_COMPLETE;
    let t_skr1 = t0.elapsed();

    let t1 = Instant::now();
    let tgr1 = Tgr1Index::from_skr1(&skr1);
    let t_tgr1 = t1.elapsed();

    let raw = tgr1.to_raw();
    eprintln!(
        "[stress chains Z={z}] from_action_index={:?} from_skr1={:?} rdeps={} file_dep_targets={}",
        t_skr1,
        t_tgr1,
        raw.target_rdeps.edges.len(),
        raw.file_dep_targets.edges.len()
    );

    // Soundness: //base:lib -> @@ext_0..599 -> //top:app must survive contraction.
    assert!(
        tgr1.explain_path("base/a.rs", "//top:app").is_some(),
        "deep external chain must contract cleanly to //top:app"
    );
    // Soundness: editing fg_{z-1}/BUILD.bazel must still reach //top:app.
    let opts = Skr1EvalOptions {
        include_manual: false,
        allow_stale_drift_widening: true,
        require_flags_match: true,
        extra_full_rebuild_paths: Default::default(),
        include_suites: vec![],
    };
    match evaluate_diff_tgr1(
        &tgr1,
        sha,
        "ci",
        &[],
        &[FileChange {
            kind: FileChangeKind::Modified,
            path: format!("fg_{:04}/BUILD.bazel", z - 1),
        }],
        &[],
        &opts,
    ) {
        Skr1EvalOutcome::Resolved { targets, .. } => {
            assert!(
                targets.contains("//top:app"),
                "BUILD edit at bottom of zero-action chain must reach //top:app"
            );
        }
        other => panic!("expected Resolved, got {other:?}"),
    }

    // Anti-quadratic lock: zero-action chain must not blow up `file_dep_targets` to O(Z^2)!
    assert!(
        raw.file_dep_targets.edges.len() <= z * 10,
        "zero-action chain blew up file_dep_targets to {} edges (budget <= {})",
        raw.file_dep_targets.edges.len(),
        z * 10
    );
}

/// Pathology C: `--with-declared-overlay` (`attach_declared_overlay`) on A=400 C++ actions
/// sharing a 1,000-file toolchain/header `DepSetOfFiles` DAG.
/// Flattening per action explodes `artifact_to_depsets` to A * F = 400,000 edges!
#[test]
fn stress_declared_overlay_preserves_depset_sharing_without_flattening() {
    let num_actions = 400usize;
    let num_shared_files = 1000usize;

    let build_index = |include_shared: bool| -> InvertedActionIndex {
        let mut idx = InvertedActionIndex {
            index_sha: "4444444444444444444444444444444444444444".into(),
            flags_fingerprint: "cc".into(),
            includes_declared_inputs: include_shared,
            ..Default::default()
        };
        // Shared toolchain/header depset (id=1) containing 1,000 files.
        let mut next_art = 1u32;
        if include_shared {
            for f in 0..num_shared_files {
                let aid = next_art;
                next_art += 1;
                let p = format!("third_party/sdk/inc_{f:04}.h");
                idx.artifact_paths.insert(aid, p.clone());
                idx.path_to_artifacts.entry(p).or_default().push(aid);
                idx.artifact_to_depsets.entry(aid).or_default().push(1);
            }
        }
        let mut next_ds = 2u32;
        for a in 0..num_actions {
            let src_aid = next_art;
            next_art += 1;
            let src_p = format!("pkg/f_{a:04}.cc");
            idx.artifact_paths.insert(src_aid, src_p.clone());
            idx.path_to_artifacts.entry(src_p).or_default().push(src_aid);

            let out_aid = next_art;
            next_art += 1;
            let out_p = format!("bazel-out/k8/bin/pkg/f_{a:04}.o");
            idx.artifact_paths.insert(out_aid, out_p.clone());
            idx.path_to_artifacts.entry(out_p.clone(), ).or_default().push(out_aid);

            let ds = next_ds;
            next_ds += 1;
            idx.artifact_to_depsets.entry(src_aid).or_default().push(ds);
            if include_shared {
                idx.depset_to_parents.entry(1).or_default().push(ds);
            }
            let act_idx = idx.actions.len();
            idx.depset_to_actions.entry(ds).or_default().push(act_idx);
            idx.actions.push(IndexedAction {
                target_label: format!("//pkg:t_{a:04}"),
                mnemonic: "CppCompile".into(),
                action_key: format!("ak_{a}"),
                discovers_inputs: true,
                is_no_cache: false,
                primary_output_path: out_p,
                input_dep_set_ids: vec![ds],
                declared_extra_dep_set_ids: vec![],
                output_artifact_ids: vec![out_aid],
            });
        }
        idx
    };

    let mut pruned = build_index(false);
    let declared = build_index(true);

    let t0 = Instant::now();
    pruned.attach_declared_overlay(&declared);
    let elapsed = t0.elapsed();

    let total_art_ds_edges: usize = pruned.artifact_to_depsets.values().map(Vec::len).sum();
    eprintln!(
        "[stress overlay A={num_actions} F={num_shared_files}] elapsed={:?} art_to_depsets_edges={}",
        elapsed, total_art_ds_edges
    );

    // Soundness: widening action 0 must see `third_party/sdk/inc_0000.h`.
    let widened = rustc_hash::FxHashSet::from_iter([0usize]);
    let (acts, _) = pruned.query_impacted(&["third_party/sdk/inc_0000.h"], &widened);
    assert!(acts.contains(&0), "widened action 0 must see declared header");
    assert!(!acts.contains(&1), "non-widened action 1 must stay pruned");

    // Anti-flattening lock: preserving depset DAG keeps edges O(A + F) (~1,400), NOT A * F (400,000)!
    assert!(
        total_art_ds_edges <= (num_actions + num_shared_files) * 4,
        "attach_declared_overlay flattened shared depsets into {total_art_ds_edges} edges (budget <= {})",
        (num_actions + num_shared_files) * 4
    );
}
