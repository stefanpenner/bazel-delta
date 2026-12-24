//! Real Bazel 8/9 end-to-end test suite for the inverted action-cache index (`src/aquery.rs`).
//!
//! Exercises actual Bazel builds + `aquery --output=streamed_proto --noinclude_commandline`
//! on temporary Bzlmod workspaces to empirically verify:
//!   1. Real C++ header pruning (`--noinclude_pruned_inputs` before vs after `bazel build`).
//!   2. Real Stale-Drift Widening (direct AND transitive `#include` drift on `main` without
//!      re-running Bazel, preserving 0 false negatives while keeping clean targets pruned).
//!   3. Scoped incremental `git-mq` patching (`aquery <single_target>` patching `main.bdla`).
//!   4. Non-spawn actions (`TemplateExpand`, `FileWrite`, `Symlink`), `TreeArtifact` directories,
//!      and `no-cache` actions (verifying none are silently dropped).
//!   5. Every soundness guard (`BUILD`/`.bzl` structural edits, `A`/`D`/`R` header shadowing
//!      & `glob()`, non-package `A`/`D` exemption, flag/platform mismatch, stale index).
//!   6. Real `select()` / platform mismatch edge case.

mod common;

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use rustc_hash::FxHashSet;
use tempfile::TempDir;

use bazel_delta::aquery::{FileChange, FileChangeKind, query_action_index};
use bazel_delta::skr1::{Skr1EvalOptions, Skr1EvalOutcome, Skr1Index, evaluate_diff_tgr1};
use bazel_delta::tcb::{CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, Skr1RawOutcome};
use bazel_delta::tgr1::{Tgr1EvalRequest, Tgr1Index};

fn write_file(dir: &Path, rel: &str, contents: &str) {
    let p = dir.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, contents).unwrap();
}

fn has_bazel() -> bool {
    Command::new("bazel").arg("--version").output().is_ok()
}

fn run_bazel(ws: &Path, args: &[&str]) {
    let out = Command::new("bazel")
        .current_dir(ws)
        .args(args)
        .output()
        .expect("failed to spawn bazel");
    assert!(
        out.status.success(),
        "bazel {:?} failed:\nstdout:\n{}\nstderr:\n{}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn change(kind: FileChangeKind, path: &str) -> FileChange {
    FileChange {
        kind,
        path: path.to_string(),
    }
}

/// Real Bazel 9 C++ header-pruning, unbuilt-vs-built soundness, stale-drift widening,
/// and scoped incremental patching end-to-end test.
///
/// Uses a header-only `cc_library` (`//lib:util` with `fast_math.h` and `big_table.h`)
/// consumed by two separate `cc_test`s (`//app:add_test` only includes `fast_math.h`;
/// `//app:table_test` only includes `big_table.h`).
#[test]
fn real_bazel_cpp_pruning_widening_and_scoped_patch() {
    if !has_bazel() {
        eprintln!("skipping real_bazel_cpp_pruning_widening_and_scoped_patch: bazel not found");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    write_file(
        ws,
        "MODULE.bazel",
        r#"
module(name = "aquery_cpp_e2e", version = "0.1.0")
bazel_dep(name = "rules_cc", version = "0.2.29")
"#,
    );
    write_file(
        ws,
        "lib/fast_math.h",
        "#pragma once\ninline int fast_add(int a, int b) { return a + b; }\n",
    );
    write_file(
        ws,
        "lib/big_table.h",
        "#pragma once\ninline int table_val() { return 42; }\n",
    );
    write_file(
        ws,
        "lib/BUILD.bazel",
        r#"
load("@rules_cc//cc:defs.bzl", "cc_library")

cc_library(
    name = "util",
    hdrs = ["fast_math.h", "big_table.h"],
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        ws,
        "app/add_test.cc",
        "#include \"lib/fast_math.h\"\nint main() { return fast_add(1, 2) == 3 ? 0 : 1; }\n",
    );
    write_file(
        ws,
        "app/table_test.cc",
        "#include \"lib/big_table.h\"\nint main() { return table_val() == 42 ? 0 : 1; }\n",
    );
    write_file(
        ws,
        "app/BUILD.bazel",
        r#"
load("@rules_cc//cc:defs.bzl", "cc_test")

cc_test(
    name = "add_test",
    srcs = ["add_test.cc"],
    deps = ["//lib:util"],
)

cc_test(
    name = "table_test",
    srcs = ["table_test.cc"],
    deps = ["//lib:util"],
)
"#,
    );

    // ------------------------------------------------------------------
    // 1. BEFORE building (`!inputsKnown()`): Bazel's AqueryUtils.java:48-59
    //    MUST fall back to full declared inputs -> sound over-approximation!
    // ------------------------------------------------------------------
    let pre_build =
        query_action_index("bazel", ws, "//...", false, &[], "M0", "plat=host").unwrap();
    assert!(
        pre_build.stats.discovers_inputs_actions >= 2,
        "expected CppCompile actions with discovers_inputs=true, got stats={:?}",
        pre_build.stats
    );
    let pre_fast_math = pre_build.query_impacted(&["lib/fast_math.h"], &FxHashSet::default()).1;
    assert!(
        pre_fast_math.contains("//app:add_test") && pre_fast_math.contains("//app:table_test"),
        "pre-build !inputsKnown() must soundly include both tests, got {pre_fast_math:?}"
    );

    // ------------------------------------------------------------------
    // 2. AFTER `bazel test //...` (`inputsKnown() == true`):
    //    `aquery --noinclude_pruned_inputs` MUST prune unused headers!
    // ------------------------------------------------------------------
    run_bazel(ws, &["test", "--noshow_progress", "//..."]);

    let mut m0_pruned =
        query_action_index("bazel", ws, "//...", false, &[], "M0", "plat=host").unwrap();
    let m0_declared =
        query_action_index("bazel", ws, "//...", true, &[], "M0", "plat=host").unwrap();

    // Check empirically whether Bazel pruned `lib/big_table.h` from `//app:add_test`
    // and `lib/fast_math.h` from `//app:table_test`.
    let post_fast_math = m0_pruned
        .query_impacted(&["lib/fast_math.h"], &FxHashSet::default())
        .1;
    let post_big_table = m0_pruned
        .query_impacted(&["lib/big_table.h"], &FxHashSet::default())
        .1;

    eprintln!(
        "empirical C++ pruning on this host: fast_math.h -> {:?}, big_table.h -> {:?}",
        post_fast_math, post_big_table
    );
    assert!(
        post_fast_math.contains("//app:add_test"),
        "add_test MUST depend on lib/fast_math.h: {post_fast_math:?}"
    );
    assert!(
        !post_fast_math.contains("//app:table_test"),
        "expected Bazel 9 --noinclude_pruned_inputs to prune lib/fast_math.h from //app:table_test, got {post_fast_math:?}"
    );
    assert!(
        post_big_table.contains("//app:table_test"),
        "table_test MUST depend on lib/big_table.h: {post_big_table:?}"
    );
    assert!(
        !post_big_table.contains("//app:add_test"),
        "expected Bazel 9 --noinclude_pruned_inputs to prune lib/big_table.h from //app:add_test, got {post_big_table:?}"
    );

    // Attach declared overlay and compile to TGR1 for Stale-Drift Widening.
    m0_pruned.attach_declared_overlay(&m0_declared);
    let tgr1 = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&m0_pruned, None));
    let eval_labels = |base: &str, drift: &[FileChange], pr: &[FileChange]| -> BTreeSet<String> {
        let dc: Vec<CanonicalChange> = drift
            .iter()
            .map(|c| CanonicalChange {
                kind: match c.kind {
                    FileChangeKind::Added => ChangeKind::Added,
                    FileChangeKind::Deleted => ChangeKind::Deleted,
                    FileChangeKind::TypeChanged => ChangeKind::TypeChanged,
                    _ => ChangeKind::Modified,
                },
                path: CanonicalPath::parse(&c.path).unwrap(),
            })
            .collect();
        let pc: Vec<CanonicalChange> = pr
            .iter()
            .map(|c| CanonicalChange {
                kind: match c.kind {
                    FileChangeKind::Added => ChangeKind::Added,
                    FileChangeKind::Deleted => ChangeKind::Deleted,
                    FileChangeKind::TypeChanged => ChangeKind::TypeChanged,
                    _ => ChangeKind::Modified,
                },
                path: CanonicalPath::parse(&c.path).unwrap(),
            })
            .collect();
        match tgr1.eval_raw(&Tgr1EvalRequest {
            base_sha: base,
            pr_flags_hash: "plat=host",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&dc),
            pr_changes: &pc,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        }) {
            Skr1RawOutcome::Resolved { raw_target_ids, .. } => raw_target_ids
                .into_iter()
                .map(|id| tgr1.targets()[id as usize].label.clone())
                .collect(),
            other => panic!("expected TGR1 Resolved, got {other:?}"),
        }
    };

    // Fresh M0 fast path: editing lib/fast_math.h hits ONLY //app:add_test.
    let fresh = eval_labels("M0", &[], &[change(FileChangeKind::Modified, "lib/fast_math.h")]);
    assert!(fresh.contains("//app:add_test"));
    assert!(!fresh.contains("//app:table_test"));

    // Stale-Drift Widening (direct `#include` added in M0..M1):
    let direct = eval_labels(
        "M1",
        &[change(FileChangeKind::Modified, "app/add_test.cc")],
        &[change(FileChangeKind::Modified, "lib/big_table.h")],
    );
    assert!(
        direct.contains("//app:add_test") && direct.contains("//app:table_test"),
        "widened TGR1 fast path must catch both tests on big_table.h: {direct:?}"
    );
    // Same drift, PR edits `lib/fast_math.h`: untouched `table_test` stays pruned!
    let pruned_still = eval_labels(
        "M1",
        &[change(FileChangeKind::Modified, "app/add_test.cc")],
        &[change(FileChangeKind::Modified, "lib/fast_math.h")],
    );
    assert!(pruned_still.contains("//app:add_test"));
    assert!(
        !pruned_still.contains("//app:table_test"),
        "untouched table_test must remain pruned under direct drift: {pruned_still:?}"
    );

    // Stale-Drift Widening (transitive `#include` added inside `fast_math.h`):
    let trans = eval_labels(
        "M1_trans",
        &[change(FileChangeKind::Modified, "lib/fast_math.h")],
        &[change(FileChangeKind::Modified, "lib/big_table.h")],
    );
    assert!(
        trans.contains("//app:add_test") && trans.contains("//app:table_test"),
        "transitive header drift widening must catch add_test: {trans:?}"
    );

    // Real rebuild at M1 after actually adding `#include "lib/big_table.h"` to `add_test.cc`:
    write_file(
        ws,
        "app/add_test.cc",
        "#include \"lib/fast_math.h\"\n#include \"lib/big_table.h\"\nint main() { return fast_add(1, table_val()) == 43 ? 0 : 1; }\n",
    );
    run_bazel(ws, &["test", "--noshow_progress", "//app:add_test"]);
    let m1_pruned =
        query_action_index("bazel", ws, "//...", false, &[], "M1", "plat=host").unwrap();
    let tgr1_m1 = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&m1_pruned, None));
    let m1_big = match tgr1_m1.eval_raw(&Tgr1EvalRequest {
        base_sha: "M1",
        pr_flags_hash: "plat=host",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &[CanonicalChange {
            kind: ChangeKind::Modified,
            path: CanonicalPath::parse("lib/big_table.h").unwrap(),
        }],
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
        base_sha_mq_mode: false,
    }) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => raw_target_ids
            .into_iter()
            .map(|id| tgr1_m1.targets()[id as usize].label.clone())
            .collect::<BTreeSet<_>>(),
        other => panic!("expected fresh M1 TGR1 Resolved, got {other:?}"),
    };
    assert!(m1_big.contains("//app:add_test") && m1_big.contains("//app:table_test"));
}

/// Real Bazel 9 non-spawn actions (`TemplateExpand`, `FileWrite`, `Symlink`),
/// `TreeArtifact` (`declare_directory`), `no-cache`, and soundness guards test.
#[test]
fn real_bazel_non_spawn_tree_artifact_nocache_and_guards() {
    if !has_bazel() {
        eprintln!(
            "skipping real_bazel_non_spawn_tree_artifact_nocache_and_guards: bazel not found"
        );
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    write_file(
        ws,
        "MODULE.bazel",
        "module(name = \"aquery_edge_cases\", version = \"0.1.0\")\n",
    );

    // Custom Starlark rules covering every non-spawn + TreeArtifact + no-cache case.
    write_file(
        ws,
        "rules/defs.bzl",
        r#"
def _tpl_expand_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".txt")
    ctx.actions.expand_template(
        template = ctx.file.tpl,
        output = out,
        substitutions = {"{WHO}": "world"},
    )
    return [DefaultInfo(files = depset([out]))]

tpl_expand = rule(
    implementation = _tpl_expand_impl,
    attrs = {"tpl": attr.label(allow_single_file = True, mandatory = True)},
)

def _sym_chain_impl(ctx):
    link = ctx.actions.declare_file(ctx.label.name + ".link")
    ctx.actions.symlink(output = link, target_file = ctx.file.src)
    return [DefaultInfo(files = depset([link]))]

sym_chain = rule(
    implementation = _sym_chain_impl,
    attrs = {"src": attr.label(allow_single_file = True, mandatory = True)},
)

def _tree_prod_impl(ctx):
    d = ctx.actions.declare_directory(ctx.label.name + "_dir")
    ctx.actions.run_shell(
        inputs = [ctx.file.seed],
        outputs = [d],
        command = "mkdir -p $2 && cp $1 $2/item.txt",
        arguments = [ctx.file.seed.path, d.path],
    )
    return [DefaultInfo(files = depset([d]))]

tree_producer = rule(
    implementation = _tree_prod_impl,
    attrs = {"seed": attr.label(allow_single_file = True, mandatory = True)},
)

def _tree_cons_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".out")
    tree = ctx.files.tree[0]
    ctx.actions.run_shell(
        inputs = [tree],
        outputs = [out],
        command = "cat $1/item.txt > $2",
        arguments = [tree.path, out.path],
    )
    return [DefaultInfo(files = depset([out]))]

tree_consumer = rule(
    implementation = _tree_cons_impl,
    attrs = {"tree": attr.label(mandatory = True)},
)

def _nocache_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".out")
    ctx.actions.run_shell(
        inputs = [ctx.file.src],
        outputs = [out],
        command = "cp $1 $2",
        arguments = [ctx.file.src.path, out.path],
        execution_requirements = {"no-cache": "1"},
    )
    return [DefaultInfo(files = depset([out]))]

nocache_rule = rule(
    implementation = _nocache_impl,
    attrs = {"src": attr.label(allow_single_file = True, mandatory = True)},
)
"#,
    );
    write_file(ws, "rules/BUILD.bazel", "exports_files([\"defs.bzl\"])\n");

    // 1. TemplateExpand -> genrule consumer
    write_file(ws, "gen/greeting.tpl", "hello {WHO}\n");
    write_file(
        ws,
        "gen/BUILD.bazel",
        r#"
load("//rules:defs.bzl", "tpl_expand")
tpl_expand(name = "expanded", tpl = "greeting.tpl")
genrule(name = "consumer", srcs = [":expanded"], outs = ["out.txt"], cmd = "cp $< $@")
"#,
    );

    // 2. Symlink -> genrule consumer
    write_file(ws, "sym/raw.txt", "raw\n");
    write_file(
        ws,
        "sym/BUILD.bazel",
        r#"
load("//rules:defs.bzl", "sym_chain")
sym_chain(name = "linked", src = "raw.txt")
genrule(name = "consumer", srcs = [":linked"], outs = ["out.txt"], cmd = "cp $< $@")
"#,
    );

    // 3. TreeArtifact (declare_directory) -> consumer
    write_file(ws, "tree/seed.txt", "tree-data\n");
    write_file(
        ws,
        "tree/BUILD.bazel",
        r#"
load("//rules:defs.bzl", "tree_producer", "tree_consumer")
tree_producer(name = "prod", seed = "seed.txt")
tree_consumer(name = "consumer", tree = ":prod")
"#,
    );

    // 4. no-cache action
    write_file(ws, "nc/input.txt", "volatile\n");
    write_file(
        ws,
        "nc/BUILD.bazel",
        r#"
load("//rules:defs.bzl", "nocache_rule")
nocache_rule(name = "task", src = "input.txt")
"#,
    );

    run_bazel(ws, &["build", "--noshow_progress", "//..."]);

    let idx = query_action_index("bazel", ws, "//...", false, &[], "M0", "plat=host").unwrap();
    assert!(
        idx.stats.non_spawn_actions >= 2,
        "expected TemplateExpand + Symlink non-spawn actions: {:?}",
        idx.stats
    );
    assert!(
        idx.stats.tree_artifacts >= 1,
        "expected TreeArtifact in aquery: {:?}",
        idx.stats
    );
    assert!(
        idx.stats.no_cache_actions >= 1,
        "expected no-cache action in aquery: {:?}",
        idx.stats
    );

    let empty = FxHashSet::default();

    // TemplateExpand chain: gen/greeting.tpl -> //gen:expanded -> //gen:consumer
    let gen_targets = idx.query_impacted(&["gen/greeting.tpl"], &empty).1;
    assert_eq!(
        gen_targets,
        BTreeSet::from(["//gen:consumer".to_string(), "//gen:expanded".to_string()])
    );

    // Symlink chain: sym/raw.txt -> //sym:linked -> //sym:consumer
    let sym_targets = idx.query_impacted(&["sym/raw.txt"], &empty).1;
    assert_eq!(
        sym_targets,
        BTreeSet::from(["//sym:consumer".to_string(), "//sym:linked".to_string()])
    );

    // TreeArtifact chain: tree/seed.txt -> //tree:prod (dir) -> //tree:consumer
    let tree_targets = idx.query_impacted(&["tree/seed.txt"], &empty).1;
    assert_eq!(
        tree_targets,
        BTreeSet::from(["//tree:consumer".to_string(), "//tree:prod".to_string()])
    );

    // no-cache action: nc/input.txt -> //nc:task
    let nc_targets = idx.query_impacted(&["nc/input.txt"], &empty).1;
    assert_eq!(nc_targets, BTreeSet::from(["//nc:task".to_string()]));

    // Compile to TGR1 and verify docs, structural drift, flags mismatch, and widening guards.
    let mut skr1_g = Skr1Index::from_action_index(&idx, None);
    skr1_g.feature_flags |=
        bazel_delta::skr1::FEAT_TARGET_META | bazel_delta::skr1::FEAT_WORKSPACE_COMPLETE;
    let tgr1_g = Tgr1Index::from_skr1(&skr1_g);
    let opts = Skr1EvalOptions::default();

    // Docs / non-build file: 0 targets!
    assert!(matches!(
        evaluate_diff_tgr1(
            &tgr1_g,
            "M0",
            "plat=host",
            &[],
            &[change(FileChangeKind::Modified, "README.md")],
            &[],
            &opts
        ),
        Skr1EvalOutcome::Resolved {
            targets,
            wildcards,
            full_rebuild: false,
            ..
        } if targets.is_empty() && wildcards.is_empty()
    ));

    // Guard 1: Root-global file in PR -> full_rebuild!
    for sf in ["MODULE.bazel", ".bazelrc"] {
        assert!(matches!(
            evaluate_diff_tgr1(
                &tgr1_g,
                "M0",
                "plat=host",
                &[],
                &[change(FileChangeKind::Modified, sf)],
                &[],
                &opts
            ),
            Skr1EvalOutcome::Resolved { full_rebuild: true, .. }
        ));
    }

    // Guard 2: Structural file in drift (M0..M1) -> Fallback!
    assert!(matches!(
        evaluate_diff_tgr1(
            &tgr1_g,
            "M1",
            "plat=host",
            &[change(FileChangeKind::Modified, "gen/BUILD.bazel")],
            &[change(FileChangeKind::Modified, "sym/raw.txt")],
            &[],
            &opts
        ),
        Skr1EvalOutcome::Fallback(_)
    ));

    // Guard 3: Flag / platform mismatch -> Fallback!
    assert!(matches!(
        evaluate_diff_tgr1(
            &tgr1_g,
            "M0",
            "plat=linux_x86_64",
            &[],
            &[change(FileChangeKind::Modified, "sym/raw.txt")],
            &[],
            &opts
        ),
        Skr1EvalOutcome::Fallback(_)
    ));

    // Guard 4: Stale index with widening disabled -> Fallback!
    let no_widen = Skr1EvalOptions {
        allow_stale_drift_widening: false,
        ..Default::default()
    };
    assert!(matches!(
        evaluate_diff_tgr1(
            &tgr1_g,
            "M1",
            "plat=host",
            &[change(FileChangeKind::Modified, "README.md")],
            &[change(FileChangeKind::Modified, "sym/raw.txt")],
            &[],
            &no_widen
        ),
        Skr1EvalOutcome::Fallback(_)
    ));
}

/// Real end-to-end CLI test for `bazel-delta index-skr1` -> `baselines/latest/.../rdeps.skr1`
/// -> `bazel-delta diff --skr1` and `bazel-delta mq-impact --skr1` (0 Bazel calls on PRs!).
#[test]
fn real_bazel_cli_index_skr1_diff_and_mq_impact_e2e() {
    if !has_bazel() {
        eprintln!("skipping real_bazel_cli_index_skr1_diff_and_mq_impact_e2e: bazel not found");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    write_file(
        ws,
        "MODULE.bazel",
        "module(name = \"skr1_cli_e2e\", version = \"0.1.0\")\n",
    );
    write_file(
        ws,
        "rules/macro.bzl",
        r#"
def my_gen(name, src, **kwargs):
    native.genrule(name = name, srcs = [src], outs = [name + ".out"], cmd = "cp $< $@", **kwargs)
"#,
    );
    write_file(ws, "rules/BUILD.bazel", "exports_files([\"macro.bzl\"])\n");
    write_file(ws, "lib/data.txt", "v1\n");
    write_file(
        ws,
        "lib/BUILD.bazel",
        r#"
load("//rules:macro.bzl", "my_gen")
my_gen(name = "lib_gen", src = "data.txt", visibility = ["//visibility:public"])
"#,
    );
    write_file(
        ws,
        "app/BUILD.bazel",
        r#"
genrule(name = "app_gen", srcs = ["//lib:lib_gen"], outs = ["app.out"], cmd = "cp $< $@")
"#,
    );
    write_file(ws, "docs/README.md", "hello\n");

    // Initialize a real git repo and commit baseline M0.
    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(ws)
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };
    run_git(&["init", "-b", "master"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "M0"]);

    let base_sha = String::from_utf8_lossy(
        &Command::new("git")
            .current_dir(ws)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap()
            .stdout,
    )
    .trim()
    .to_string();

    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    let cache_dir = ws.join(".git/mq/cache");

    // 1. Index M0 into unified `.git/mq/cache/baselines/<id>/rdeps.skr1`!
    let idx_out = Command::new(bin)
        .args([
            "index-skr1",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazel-arg=--lockfile_mode=off",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--branch",
            "master",
        ])
        .output()
        .unwrap();
    assert!(
        idx_out.status.success(),
        "index-skr1 failed:\n{}",
        String::from_utf8_lossy(&idx_out.stderr)
    );
    assert!(
        cache_dir
            .join("baselines/latest/master-default/rdeps.skr1")
            .is_file()
    );
    assert!(
        cache_dir
            .join("baselines/latest/master-default/manifest.json")
            .is_file()
    );

    // 2. Edit `lib/data.txt` -> `bazel-delta diff --base HEAD --skr1` resolves in <5 ms with 0 Bazel calls!
    //    Pass a bogus `--bazelPath /nonexistent/bazel` to PROVE Bazel is never spawned!
    write_file(ws, "lib/data.txt", "v2\n");
    let diff_out = Command::new(bin)
        .args([
            "diff",
            "--base",
            "HEAD",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--skr1",
            cache_dir.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        diff_out.status.success(),
        "diff --skr1 failed:\n{}",
        String::from_utf8_lossy(&diff_out.stderr)
    );
    let diff_json: serde_json::Value = serde_json::from_slice(&diff_out.stdout).unwrap();
    assert_eq!(diff_json["skr1_fast_path"], serde_json::json!(true));
    assert_eq!(
        diff_json["impacted_targets"],
        serde_json::json!(["//app:app_gen", "//lib:lib_gen"])
    );

    // 3. Edit `.bzl` (`rules/macro.bzl`) -> resolves via FileDeps to `//lib:all` + downstream `//app:app_gen`
    //    still with `/nonexistent/bazel` (0 Bazel calls)!
    run_git(&["checkout", "--", "lib/data.txt"]);
    write_file(
        ws,
        "rules/macro.bzl",
        r#"
def my_gen(name, src, **kwargs):
    native.genrule(name = name, srcs = [src], outs = [name + ".out"], cmd = "cat $< > $@", **kwargs)
"#,
    );
    let bzl_out = Command::new(bin)
        .args([
            "diff",
            "--base",
            "HEAD",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--skr1",
            cache_dir.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        bzl_out.status.success(),
        "bzl diff --skr1 failed:\n{}",
        String::from_utf8_lossy(&bzl_out.stderr)
    );
    let bzl_json: serde_json::Value = serde_json::from_slice(&bzl_out.stdout).unwrap();
    let bzl_targets: Vec<&str> = bzl_json["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        bzl_targets.contains(&"//lib:all") && bzl_targets.contains(&"//app:app_gen"),
        "expected //lib:all and //app:app_gen for macro.bzl edit, got {bzl_targets:?}"
    );

    // 4. Batch `mq-impact --skr1` with `/nonexistent/bazel` (0 Bazel calls for 3 items)!
    run_git(&["checkout", "--", "rules/macro.bzl"]);
    let mq_req = serde_json::json!({
        "schema_version": 1,
        "base_sha": base_sha,
        "changes": [
            { "id": "edit_lib", "paths": ["lib/data.txt"] },
            { "id": "edit_empty", "paths": [] },
            { "id": "edit_untracked", "paths": ["docs/README.md"] },
            { "id": "edit_root", "paths": ["MODULE.bazel"] }
        ]
    });
    let mut child = Command::new(bin)
        .args([
            "mq-impact",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--skr1",
            cache_dir.to_str().unwrap(),
        ])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(mq_req.to_string().as_bytes())
        .unwrap();
    let mq_out = child.wait_with_output().unwrap();
    assert!(
        mq_out.status.success(),
        "mq-impact --skr1 failed:\n{}",
        String::from_utf8_lossy(&mq_out.stderr)
    );
    let mq_json: serde_json::Value = serde_json::from_slice(&mq_out.stdout).unwrap();
    assert_eq!(mq_json["results"]["edit_lib"]["mode"], "scoped");
    assert_eq!(
        mq_json["results"]["edit_lib"]["affected"],
        serde_json::json!(["//app:app_gen", "//lib:lib_gen"])
    );
    assert_eq!(mq_json["results"]["edit_empty"]["mode"], "scoped");
    assert_eq!(
        mq_json["results"]["edit_empty"]["affected"],
        serde_json::json!([])
    );
    assert_eq!(mq_json["results"]["edit_untracked"]["mode"], "barrier");
    assert_eq!(
        mq_json["results"]["edit_untracked"]["barrier_class"],
        "untracked"
    );
    assert_eq!(mq_json["results"]["edit_root"]["mode"], "barrier");
}

/// Real Bazel 9 test for two subtle real-world `aquery` gotchas:
///   1. `select()` branches: `aquery` only sees the active configuration's branch,
///      so changing build flags/configs MUST mismatch `flags_fingerprint` and fall back.
///   2. `filegroup` / `alias` wrappers own 0 actions in `aquery`, yet files passed through
///      them STILL resolve cleanly to the real downstream action-owning target.
#[test]
fn real_bazel_select_and_wrapper_targets_gotchas() {
    if !has_bazel() {
        eprintln!("skipping real_bazel_select_and_wrapper_targets_gotchas: bazel not found");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    write_file(
        ws,
        "MODULE.bazel",
        "module(name = \"aquery_select_gotcha\", version = \"0.1.0\")\n",
    );
    write_file(ws, "pkg/default.txt", "default\n");
    write_file(ws, "pkg/alt.txt", "alt\n");
    write_file(ws, "pkg/wrapped.txt", "wrapped\n");
    write_file(
        ws,
        "pkg/BUILD.bazel",
        r#"
config_setting(
    name = "alt_mode",
    define_values = {"mode": "alt"},
)

filegroup(
    name = "fg_inputs",
    srcs = ["wrapped.txt"],
)

alias(
    name = "consumer_alias",
    actual = ":consumer",
)

genrule(
    name = "consumer",
    srcs = [":fg_inputs"] + select({
        ":alt_mode": ["alt.txt"],
        "//conditions:default": ["default.txt"],
    }),
    outs = ["out.txt"],
    cmd = "cat $(SRCS) > $@",
)
"#,
    );

    // Default config: only `default.txt` and `wrapped.txt` appear in the action graph.
    let idx_default = query_action_index(
        "bazel",
        ws,
        "//...",
        false,
        &[],
        "M0",
        "define:mode=default",
    )
    .unwrap();

    let empty = FxHashSet::default();
    // `filegroup` + `alias` produce 0 actions themselves, so only `//pkg:consumer` is emitted.
    let wrapped_hits = idx_default.query_impacted(&["pkg/wrapped.txt"], &empty).1;
    assert_eq!(wrapped_hits, BTreeSet::from(["//pkg:consumer".to_string()]));
    assert!(!wrapped_hits.contains("//pkg:fg_inputs"));
    assert!(!wrapped_hits.contains("//pkg:consumer_alias"));

    // Active select() branch (`default.txt`) hits; inactive (`alt.txt`) has 0 hits under default flags.
    assert_eq!(
        idx_default.query_impacted(&["pkg/default.txt"], &empty).1,
        BTreeSet::from(["//pkg:consumer".to_string()])
    );
    assert!(
        idx_default
            .query_impacted(&["pkg/alt.txt"], &empty)
            .1
            .is_empty()
    );

    // Switching flags to `--define=mode=alt` MUST trigger flags-hash Fallback in TGR1!
    let mut skr1_def = Skr1Index::from_action_index(&idx_default, None);
    skr1_def.feature_flags |=
        bazel_delta::skr1::FEAT_TARGET_META | bazel_delta::skr1::FEAT_WORKSPACE_COMPLETE;
    let tgr1_def = Tgr1Index::from_skr1(&skr1_def);
    assert!(matches!(
        evaluate_diff_tgr1(
            &tgr1_def,
            "M0",
            "define:mode=alt",
            &[],
            &[change(FileChangeKind::Modified, "pkg/alt.txt")],
            &[],
            &Skr1EvalOptions::default(),
        ),
        Skr1EvalOutcome::Fallback(_)
    ));

    // Indexing under `--define=mode=alt` sees `alt.txt` and NOT `default.txt`.
    let idx_alt = query_action_index(
        "bazel",
        ws,
        "//...",
        false,
        &["--define=mode=alt".to_string()],
        "M0",
        "define:mode=alt",
    )
    .unwrap();
    assert_eq!(
        idx_alt.query_impacted(&["pkg/alt.txt"], &empty).1,
        BTreeSet::from(["//pkg:consumer".to_string()])
    );
    assert!(
        idx_alt
            .query_impacted(&["pkg/default.txt"], &empty)
            .1
            .is_empty()
    );
}

/// Real Bazel 9 Bzlmod + external repos + `test_suite` E2E test for `SKR1`:
/// 1. Granular `MODULE.bazel.lock` bump of `@ext_a` hits ONLY `//svc_a:uses_a_test` (0 Bazel calls).
/// 2. Granular `MODULE.bazel.lock` bump of `@ext_b` hits ONLY `//svc_b:uses_b_test` (0 Bazel calls).
/// 3. `local_path_override` repo `@ext_local` target `//svc_local:uses_local_test` is indexed.
/// 4. Root `MODULE.bazel` edit returns `full_rebuild: true` (0 Bazel calls).
/// 5. `--rule-class *_test --include-suite //suite:matrix` includes `manual` member
///    `//suite:manual_member_test` while excluding unrelated `//suite:unrelated_manual_test`.
/// 6. Requesting an unindexed suite (`--include-suite //suite:missing`) fails closed to Bazel.
/// 7. `--full-if custom/trigger.txt` triggers `full_rebuild: true`.
#[test]
fn real_bazel_skr1_bzlmod_external_repos_and_suite_e2e() {
    if !has_bazel() {
        eprintln!("skipping real_bazel_skr1_bzlmod_external_repos_and_suite_e2e: bazel not on PATH");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path().join("ws");
    let local_ext = tmp.path().join("ext_local_repo");
    fs::create_dir_all(&ws).unwrap();
    let _bazel_guard = common::BazelShutdownGuard::new(&ws);
    fs::create_dir_all(&local_ext).unwrap();

    // External local_path_override repo
    write_file(&local_ext, "MODULE.bazel", "module(name = \"ext_local\", version = \"0.1.0\")\n");
    write_file(
        &local_ext,
        "BUILD.bazel",
        "exports_files([\"data.txt\"])\n",
    );
    write_file(&local_ext, "data.txt", "local_v1\n");

    // Main workspace with a real Bzlmod module_extension producing two independent repos
    // (`ext_a` and `ext_b`) plus `local_path_override` (`ext_local`).
    write_file(
        &ws,
        "MODULE.bazel",
        &format!(
            r#"module(name = "skr1_bzlmod_e2e", version = "0.1.0")

bazel_dep(name = "ext_local", version = "0.1.0")
local_path_override(
    module_name = "ext_local",
    path = "{}",
)

ext = use_extension("//:ext.bzl", "ext")
ext.repo(name = "ext_a", content = "alpha_v1")
ext.repo(name = "ext_b", content = "beta_v1")
use_repo(ext, "ext_a", "ext_b")
"#,
            local_ext.display().to_string().replace('\\', "/")
        ),
    );
    write_file(
        &ws,
        "ext.bzl",
        r#"def _gen_repo_impl(rctx):
    rctx.file("BUILD.bazel", 'exports_files(["val.txt"])\n')
    rctx.file("val.txt", rctx.attr.content + "\n")

_gen_repo = repository_rule(
    implementation = _gen_repo_impl,
    attrs = {"content": attr.string(mandatory = True)},
)

def _ext_impl(mctx):
    for mod in mctx.modules:
        for r in mod.tags.repo:
            _gen_repo(name = r.name, content = r.content)

ext = module_extension(
    implementation = _ext_impl,
    tag_classes = {
        "repo": tag_class(attrs = {
            "name": attr.string(mandatory = True),
            "content": attr.string(mandatory = True),
        }),
    },
)
"#,
    );
    write_file(&ws, "BUILD.bazel", "");
    write_file(
        &ws,
        "test_rule.bzl",
        r##"def _my_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(out, "#!/bin/sh\nexit 0\n", is_executable = True)
    runfiles = ctx.runfiles(files = ctx.files.srcs + ctx.files.data)
    return [DefaultInfo(executable = out, runfiles = runfiles)]

my_test = rule(
    implementation = _my_test_impl,
    attrs = {
        "srcs": attr.label_list(allow_files = True),
        "data": attr.label_list(allow_files = True),
    },
    test = True,
)
"##,
    );
    write_file(
        &ws,
        "svc_a/BUILD.bazel",
        r#"load("//:test_rule.bzl", "my_test")
my_test(
    name = "uses_a_test",
    srcs = ["test_a.sh"],
    data = ["@ext_a//:val.txt"],
)
"#,
    );
    write_file(&ws, "svc_a/test_a.sh", "#!/bin/sh\nexit 0\n");
    write_file(
        &ws,
        "svc_b/BUILD.bazel",
        r#"load("//:test_rule.bzl", "my_test")
my_test(
    name = "uses_b_test",
    srcs = ["test_b.sh"],
    data = ["@ext_b//:val.txt"],
)
"#,
    );
    write_file(&ws, "svc_b/test_b.sh", "#!/bin/sh\nexit 0\n");
    write_file(
        &ws,
        "svc_local/BUILD.bazel",
        r#"load("//:test_rule.bzl", "my_test")
my_test(
    name = "uses_local_test",
    srcs = ["test_local.sh"],
    data = ["@ext_local//:data.txt"],
)
"#,
    );
    write_file(&ws, "svc_local/test_local.sh", "#!/bin/sh\nexit 0\n");

    write_file(
        &ws,
        "suite/BUILD.bazel",
        r#"load("//:test_rule.bzl", "my_test")
my_test(
    name = "manual_member_test",
    srcs = ["member.sh"],
    tags = ["manual"],
)

my_test(
    name = "unrelated_manual_test",
    srcs = ["unrelated.sh"],
    tags = ["manual"],
)

test_suite(
    name = "matrix",
    tags = ["manual"],
    tests = [":manual_member_test"],
)
"#,
    );
    write_file(&ws, "suite/member.sh", "#!/bin/sh\nexit 0\n");
    write_file(&ws, "suite/unrelated.sh", "#!/bin/sh\nexit 0\n");
    write_file(&ws, "custom/trigger.txt", "v1\n");

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for rel in [
            "svc_a/test_a.sh",
            "svc_b/test_b.sh",
            "svc_local/test_local.sh",
            "suite/member.sh",
            "suite/unrelated.sh",
        ] {
            let p = ws.join(rel);
            let mut perms = fs::metadata(&p).unwrap().permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&p, perms).unwrap();
        }
    }

    // Generate real Bazel 9 MODULE.bazel.lock before initial git commit.
    run_bazel(&ws, &["mod", "deps", "--lockfile_mode=update"]);
    assert!(ws.join("MODULE.bazel.lock").is_file());

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&ws)
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .output()
            .expect("git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    run_git(&["init", "-q"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);
    run_git(&["add", "."]);
    run_git(&["commit", "-q", "-m", "base"]);
    let base_sha = run_git(&["rev-parse", "HEAD"]);

    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    let cache_dir = ws.join(".git/mq/cache");

    // Index baseline once including both `//...` and `//suite:matrix`!
    let idx_out = Command::new(bin)
        .args([
            "index-skr1",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--query",
            "//... + //suite:matrix",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--branch",
            "main",
        ])
        .output()
        .expect("index-skr1");
    assert!(
        idx_out.status.success(),
        "index-skr1 failed: {}",
        String::from_utf8_lossy(&idx_out.stderr)
    );

    // 1. Mutate ONLY `ext_a` entry inside `MODULE.bazel.lock` (simulating a lockfile update
    //    for a single external repo without touching MODULE.bazel!).
    let lock_orig = fs::read_to_string(ws.join("MODULE.bazel.lock")).unwrap();
    assert!(
        lock_orig.contains("alpha_v1") && lock_orig.contains("beta_v1"),
        "expected both ext_a and ext_b in MODULE.bazel.lock"
    );
    write_file(&ws, "MODULE.bazel.lock", &lock_orig.replace("alpha_v1", "alpha_v2"));
    let out_a = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &base_sha,
            "--skr1",
            cache_dir.to_str().unwrap(),
            "--rule-class",
            "*_test",
            "--json",
        ])
        .output()
        .expect("diff ext_a");
    assert!(
        out_a.status.success(),
        "diff ext_a failed: {}",
        String::from_utf8_lossy(&out_a.stderr)
    );
    let json_a: serde_json::Value = serde_json::from_slice(&out_a.stdout).unwrap();
    assert_eq!(json_a["skr1_fast_path"], true);
    assert_eq!(json_a["full_rebuild"], false);
    let targets_a: Vec<&str> = json_a["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(
        targets_a.contains(&"//svc_a:uses_a_test"),
        "expected //svc_a:uses_a_test on ext_a lockfile bump, got {targets_a:?}"
    );
    assert!(
        !targets_a.contains(&"//svc_b:uses_b_test"),
        "ext_a bump must NOT invalidate //svc_b:uses_b_test, got {targets_a:?}"
    );

    // 2. Mutate ONLY `ext_b` entry inside `MODULE.bazel.lock`.
    write_file(&ws, "MODULE.bazel.lock", &lock_orig.replace("beta_v1", "beta_v2"));
    let out_b = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &base_sha,
            "--skr1",
            cache_dir.to_str().unwrap(),
            "--rule-class",
            "*_test",
            "--json",
        ])
        .output()
        .expect("diff ext_b");
    assert!(out_b.status.success());
    let json_b: serde_json::Value = serde_json::from_slice(&out_b.stdout).unwrap();
    let targets_b: Vec<&str> = json_b["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(targets_b.contains(&"//svc_b:uses_b_test"));
    assert!(!targets_b.contains(&"//svc_a:uses_a_test"));
    write_file(&ws, "MODULE.bazel.lock", &lock_orig);

    // 3. Edit `suite/member.sh` and `suite/unrelated.sh` with `--include-suite //suite:matrix`:
    //    `manual_member_test` MUST be included while `unrelated_manual_test` stays excluded!
    write_file(&ws, "suite/member.sh", "#!/bin/sh\n# changed\nexit 0\n");
    write_file(&ws, "suite/unrelated.sh", "#!/bin/sh\n# changed\nexit 0\n");
    let out_suite = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &base_sha,
            "--skr1",
            cache_dir.to_str().unwrap(),
            "--rule-class",
            "*_test",
            "--include-suite",
            "//suite:matrix",
            "--json",
        ])
        .output()
        .expect("diff suite");
    assert!(
        out_suite.status.success(),
        "diff suite failed: {}",
        String::from_utf8_lossy(&out_suite.stderr)
    );
    let json_suite: serde_json::Value = serde_json::from_slice(&out_suite.stdout).unwrap();
    assert_eq!(json_suite["skr1_fast_path"], true);
    let targets_suite: Vec<&str> = json_suite["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert_eq!(targets_suite, vec!["//suite:manual_member_test"]);

    // 4. Requesting an unindexed suite MUST fall back to Bazel (failing against /nonexistent/bazel).
    let out_missing = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &base_sha,
            "--skr1",
            cache_dir.to_str().unwrap(),
            "--include-suite",
            "//suite:not_indexed",
        ])
        .output()
        .expect("diff missing suite");
    assert!(
        !out_missing.status.success(),
        "expected unindexed suite to fail closed to Bazel (and fail on /nonexistent/bazel)"
    );

    // 5. `--full-if custom/trigger.txt` triggers `full_rebuild: true` with 0 Bazel calls.
    write_file(&ws, "custom/trigger.txt", "v2\n");
    let out_full = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &base_sha,
            "--skr1",
            cache_dir.to_str().unwrap(),
            "--full-if",
            "custom/trigger.txt",
            "--json",
        ])
        .output()
        .expect("diff full-if");
    assert!(out_full.status.success());
    let json_full: serde_json::Value = serde_json::from_slice(&out_full.stdout).unwrap();
    assert_eq!(json_full["full_rebuild"], true);
    assert_eq!(json_full["skr1_fast_path"], true);
}

/// Real Bazel E2E witness for B1 / P0.1:
/// Multi-hop zero-action forwarding chain (`//core:fg` `filegroup(glob(["*.txt"]))` loading
/// `//core:defs.bzl` -> `//mid:fg_alias` `alias` -> `//app:gen` `genrule` -> `//app:app_test`)
/// MUST NOT drop `//app:app_test` on `Added core/b.txt` OR `Modified core/defs.bzl` under
/// BOTH `--format tgr1` AND `--format skr1`!
#[test]
fn real_bazel_cross_package_glob_forwarding_chain_tgr1_and_skr1() {
    if !has_bazel() {
        eprintln!("skipping real_bazel_cross_package_glob_forwarding_chain_tgr1_and_skr1: bazel not found");
        return;
    }
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _shutdown = common::BazelShutdownGuard::new(ws);

    write_file(ws, "MODULE.bazel", "module(name = \"fwd_chain\", version = \"0.1.0\")\n");
    write_file(
        ws,
        "core/defs.bzl",
        "def make_fg(name):\n    native.filegroup(name = name, srcs = native.glob([\"*.txt\"]), visibility = [\"//visibility:public\"])\n",
    );
    write_file(
        ws,
        "core/BUILD.bazel",
        "load(\"//core:defs.bzl\", \"make_fg\")\nmake_fg(name = \"fg\")\n",
    );
    write_file(ws, "core/a.txt", "alpha\n");
    write_file(
        ws,
        "mid/BUILD.bazel",
        "alias(name = \"fg_alias\", actual = \"//core:fg\", visibility = [\"//visibility:public\"])\n",
    );
    write_file(
        ws,
        "app/rules.bzl",
        r##"def _my_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(out, "#!/bin/sh\nexit 0\n", is_executable = True)
    return [DefaultInfo(executable = out, runfiles = ctx.runfiles(files = ctx.files.data))]

my_test = rule(
    implementation = _my_test_impl,
    attrs = {"data": attr.label_list(allow_files = True)},
    test = True,
)
"##,
    );
    write_file(
        ws,
        "app/BUILD.bazel",
        r#"load(":rules.bzl", "my_test")
genrule(
    name = "gen",
    srcs = ["//mid:fg_alias"],
    outs = ["out.txt"],
    cmd = "cat $(SRCS) > $@",
)
my_test(
    name = "app_test",
    data = [":gen"],
)
"#,
    );

    // Settle `MODULE.bazel.lock` via `aquery` before initial commit so Bazel doesn't modify it between index runs.
    run_bazel(ws, &["aquery", "//..."]);

    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(ws)
            .args(args)
            .output()
            .expect("git");
        assert!(out.status.success(), "git {:?} failed: {}", args, String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    git(&["init", "-b", "main"]);
    git(&["config", "commit.gpgsign", "false"]);
    git(&["config", "user.email", "test@example.com"]);
    git(&["config", "user.name", "Test"]);
    git(&["add", "."]);
    git(&["commit", "-m", "baseline"]);
    let base_sha = git(&["rev-parse", "HEAD"]);

    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    let idx_dir = TempDir::new().unwrap();
    let tgr1_path = idx_dir.path().join("baseline.tgr1");
    let skr1_path = idx_dir.path().join("baseline.skr1");

    for (fmt, out_path) in [("tgr1", &tgr1_path), ("skr1", &skr1_path)] {
        let out = Command::new(bin)
            .args([
                "index-skr1",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--format",
                fmt,
                "--output",
                out_path.to_str().unwrap(),
            ])
            .output()
            .expect("index-skr1");
        assert!(
            out.status.success(),
            "index-skr1 --format {fmt} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Scenario 1: Add `core/b.txt` matched by `glob(["*.txt"])` through `//core:fg` -> `//mid:fg_alias` -> `//app:gen` -> `//app:app_test`.
    write_file(ws, "core/b.txt", "beta\n");
    git(&["add", "core/b.txt"]);
    git(&["commit", "-m", "add globbed file"]);
    let sha_add = git(&["rev-parse", "HEAD"]);

    for (fmt, idx_path) in [("tgr1", &tgr1_path), ("skr1", &skr1_path)] {
        let out = Command::new(bin)
            .args([
                "diff",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--bazelPath",
                "/nonexistent/bazel",
                "--base",
                &base_sha,
                "--head",
                &sha_add,
                "--skr1",
                idx_path.to_str().unwrap(),
                "--json",
            ])
            .output()
            .expect("diff add");
        assert!(
            out.status.success(),
            "B1 ({fmt}) glob add failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let j: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(j["skr1_fast_path"], true);
        let targets: Vec<String> = j["impacted_targets"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|v| v.as_str().map(String::from))
            .collect();
        assert!(
            targets.iter().any(|t| t == "//app:app_test"),
            "B1 ({fmt}): adding core/b.txt via glob -> filegroup -> alias MUST reach //app:app_test, got {targets:?}"
        );
    }

    // Scenario 2: Edit `core/defs.bzl` loaded by `core/BUILD.bazel` -> MUST also reach `//app:app_test`!
    git(&["checkout", "-B", "bzl_branch", &base_sha]);
    write_file(
        ws,
        "core/defs.bzl",
        "# edited\ndef make_fg(name):\n    native.filegroup(name = name, srcs = native.glob([\"*.txt\"]), visibility = [\"//visibility:public\"])\n",
    );
    git(&["add", "core/defs.bzl"]);
    git(&["commit", "-m", "edit defs.bzl"]);
    let sha_bzl = git(&["rev-parse", "HEAD"]);

    for (fmt, idx_path) in [("tgr1", &tgr1_path), ("skr1", &skr1_path)] {
        let out = Command::new(bin)
            .args([
                "diff",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--bazelPath",
                "/nonexistent/bazel",
                "--base",
                &base_sha,
                "--head",
                &sha_bzl,
                "--skr1",
                idx_path.to_str().unwrap(),
                "--json",
            ])
            .output()
            .expect("diff bzl");
        assert!(
            out.status.success(),
            "B1 ({fmt}) bzl edit failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let j: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(j["skr1_fast_path"], true);
        let targets: Vec<String> = j["impacted_targets"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|v| v.as_str().map(String::from))
            .collect();
        assert!(
            targets.iter().any(|t| t == "//app:app_test"),
            "B1 ({fmt}): editing core/defs.bzl via filegroup -> alias MUST reach //app:app_test, got {targets:?}"
        );
    }
}

/// Optional corpus profiler (run with `AQUERY_PB_DIR=<dir> cargo test --release --test aquery_inverted_index profile_captured_aquery_corpus -- --ignored --nocapture`).
#[test]
#[ignore]
fn profile_captured_aquery_corpus() {
    use std::fs::File;
    use std::io::BufReader;
    use std::time::Instant;

    let dir = std::env::var("AQUERY_PB_DIR").expect("set AQUERY_PB_DIR");
    for repo in ["bazel-delta", "sc-rs", "rules_python", "bazel"] {
        let path = Path::new(&dir).join(format!("{repo}_aquery_noprune.pb"));
        if !path.exists() {
            continue;
        }
        let bytes = fs::metadata(&path).unwrap().len();
        let t0 = Instant::now();
        let file = File::open(&path).unwrap();
        let idx = bazel_delta::aquery::InvertedActionIndex::from_streamed_proto(
            BufReader::with_capacity(1024 * 1024, file),
            "M0",
            "host",
        )
        .unwrap();
        let decode_ms = t0.elapsed().as_secs_f64() * 1000.0;

        // Pick a real workspace source file to time reverse lookup.
        let mut src_samples: Vec<&str> = idx
            .known_source_files
            .iter()
            .map(String::as_str)
            .filter(|p| {
                p.ends_with(".rs")
                    || p.ends_with(".java")
                    || p.ends_with(".cc")
                    || p.ends_with(".py")
                    || p.ends_with(".bzl")
            })
            .collect();
        src_samples.sort_unstable();
        let sample = src_samples
            .get(src_samples.len() / 2)
            .copied()
            .unwrap_or("");

        let empty = FxHashSet::default();
        let t_q = Instant::now();
        let (hit_actions, hit_targets) = idx.query_impacted(&[sample], &empty);
        let query_us = t_q.elapsed().as_secs_f64() * 1_000_000.0;

        // Count duplicate execpaths (multi-config / shared paths) and top mnemonics.
        let multi_art_paths = idx
            .path_to_artifacts
            .values()
            .filter(|v| v.len() > 1)
            .count();
        let mut mnemonics: Vec<(&String, &usize)> = idx.stats.mnemonic_counts.iter().collect();
        mnemonics.sort_by(|a, b| b.1.cmp(a.1));
        let top5: Vec<String> = mnemonics
            .into_iter()
            .take(5)
            .map(|(k, v)| format!("{k}:{v}"))
            .collect();

        println!(
            "\n=== [{repo}] raw={bytes} B | decode+invert={decode_ms:.1} ms ===\n\
             frames={} actions={} targets={} artifacts={} (tree={}, multi_path={}) dep_sets={} (direct_e={}, trans_e={})\n\
             discovers_inputs={} no_cache={} non_spawn={} aspect={} known_sources={} known_pkgs={}\n\
             top5_mnemonics={:?}\n\
             sample_lookup({sample:?}) -> {} actions, {} targets in {query_us:.1} us",
            idx.stats.frames,
            idx.stats.actions,
            idx.stats.targets,
            idx.stats.artifacts,
            idx.stats.tree_artifacts,
            multi_art_paths,
            idx.stats.dep_sets,
            idx.stats.dep_set_direct_edges,
            idx.stats.dep_set_transitive_edges,
            idx.stats.discovers_inputs_actions,
            idx.stats.no_cache_actions,
            idx.stats.non_spawn_actions,
            idx.stats.aspect_actions,
            idx.known_source_files.len(),
            idx.known_packages.len(),
            top5,
            hit_actions.len(),
            hit_targets.len(),
        );
    }
}

/// Real Bazel E2E regression test for the adversarial audit P0 findings (tested explicitly
/// across BOTH `--format tgr1` AND `--format skr1` wire formats!):
/// - C01 / F-04: `build_test` through an `alias` + zero-action forwarding wrapper chain
/// - C03 / F-03: manual zero-action `filegroup` with `tags = ["manual", "mq-barrier"]`
/// - C02 / F-02: `mq-impact` newly added source file inside a `glob()` package on clean `base_sha`
/// - C06 / F-01: `mq-impact` `MODULE.bazel.lock` -> `BarrierClass::Structural`
/// - N01 (P0.1): Cross-package `glob()` -> zero-action `filegroup` -> downstream consumer on added file
#[test]
fn real_bazel_skr1_forwarding_build_test_and_manual_filegroup_barrier_e2e() {
    if Command::new("bazel").arg("--version").output().is_err() {
        eprintln!("skipping real_bazel_skr1_forwarding_build_test_and_manual_filegroup_barrier_e2e: bazel not found");
        return;
    }
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _guard = common::BazelShutdownGuard::new(ws);

    write_file(ws, "MODULE.bazel", "module(name = \"adv_e2e\")\n");
    write_file(
        ws,
        "rules.bzl",
        r##"
def _fwd_impl(ctx):
    return [ctx.attr.target[DefaultInfo]]

forwarding_wrapper = rule(
    implementation = _fwd_impl,
    attrs = {"target": attr.label(mandatory = True)},
)

def _build_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(out, "#!/bin/sh\nexit 0\n", is_executable = True)
    deps_files = depset(transitive = [d[DefaultInfo].files for d in ctx.attr.deps])
    return [DefaultInfo(executable = out, files = depset([out], transitive = [deps_files]))]

custom_build_test = rule(
    implementation = _build_test_impl,
    test = True,
    attrs = {"deps": attr.label_list()},
)
"##,
    );
    write_file(
        ws,
        "BUILD.bazel",
        r#"
filegroup(
    name = "mq_barrier_inputs",
    srcs = ["policy.toml", "//lib:Cargo.toml"],
    tags = ["manual", "mq-barrier"],
)
"#,
    );
    write_file(ws, "policy.toml", "v = 1\n");
    write_file(ws, "lib/Cargo.toml", "[package]\nname = \"lib\"\n");
    write_file(ws, "lib/src_a.txt", "alpha\n");
    write_file(
        ws,
        "lib/BUILD.bazel",
        r#"
load("//:rules.bzl", "forwarding_wrapper", "custom_build_test")

exports_files(["Cargo.toml"])

genrule(
    name = "core_lib",
    srcs = glob(["*.txt"]),
    outs = ["core_lib.out"],
    cmd = "cat $(SRCS) > $@",
)

forwarding_wrapper(
    name = "core_lib_wrapped",
    target = ":core_lib",
)

alias(
    name = "core_lib_alias",
    actual = ":core_lib_wrapped",
)

custom_build_test(
    name = "wrapped_build_test",
    deps = [":core_lib_alias"],
    tags = ["manual"],
)

test_suite(
    name = "verify_matrix",
    tests = [":wrapped_build_test"],
)

filegroup(
    name = "glob_inputs",
    srcs = glob(["*.txt"]),
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        ws,
        "consumer/BUILD.bazel",
        r#"
genrule(
    name = "uses_glob_fg",
    srcs = ["//lib:glob_inputs"],
    outs = ["combined.txt"],
    cmd = "cat $(SRCS) > $@",
)
"#,
    );

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(ws)
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    run_git(&["init", "-b", "main"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "base"]);
    let base_sha = run_git(&["rev-parse", "HEAD"]);

    let out_dir = TempDir::new().unwrap();
    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    for (fmt_arg, expected_fmt) in [("tgr1", "TGR1"), ("skr1", "TGR1")] {
        let idx_path = out_dir.path().join(format!("rdeps.{fmt_arg}"));
        let idx_out = Command::new(bin)
            .args([
                "index-skr1",
                "--workspacePath",
                ws.to_str().unwrap(),
                "--bazel-arg=--lockfile_mode=off",
                "--query",
                "//... + //lib:verify_matrix",
                "--format",
                fmt_arg,
                "--output",
                idx_path.to_str().unwrap(),
                "--flags-hash",
                "test-cfg",
            ])
            .output()
            .unwrap();
        assert!(
            idx_out.status.success(),
            "index-skr1 ({fmt_arg}) failed: {}",
            String::from_utf8_lossy(&idx_out.stderr)
        );

        let idx = bazel_delta::baseline::ReverseIndex::read_from_path(&idx_path).unwrap();
        assert_eq!(
            idx.format_name(),
            expected_fmt,
            "index-skr1 --format {fmt_arg} must emit {expected_fmt} magic (retired skr1 writes TGR1)"
        );
        let cfg = bazel_delta::mq_impact::MqImpactConfig {
            universe: vec!["//...".into(), "//lib:verify_matrix".into()],
            ..Default::default()
        };
        let changes = vec![
            bazel_delta::mq_impact::ImpactChange {
                id: "edit_src".into(),
                paths: vec!["lib/src_a.txt".into()],
                file_changes: vec![],
            },
            bazel_delta::mq_impact::ImpactChange {
                id: "edit_cargo".into(),
                paths: vec!["lib/Cargo.toml".into()],
                file_changes: vec![],
            },
            bazel_delta::mq_impact::ImpactChange {
                id: "edit_lock".into(),
                paths: vec!["MODULE.bazel.lock".into()],
                file_changes: vec![],
            },
        ];
        let res = idx
            .evaluate_mq_batch(ws, &base_sha, &cfg, &changes, Some("test-cfg"))
            .unwrap();

        assert_eq!(res["edit_src"].mode, bazel_delta::mq_impact::ImpactMode::Scoped);
        assert!(
            res["edit_src"]
                .verify
                .contains(&"//lib:wrapped_build_test".to_string()),
            "{expected_fmt}: build_test through alias + forwarding_wrapper must be hit, got {:?}",
            res["edit_src"]
        );
        assert_eq!(res["edit_cargo"].mode, bazel_delta::mq_impact::ImpactMode::Barrier);
        assert_eq!(
            res["edit_cargo"].barrier_class,
            bazel_delta::mq_impact::BarrierClass::MqBarrierTag
        );
        assert_eq!(res["edit_lock"].mode, bazel_delta::mq_impact::ImpactMode::Barrier);
        assert_eq!(
            res["edit_lock"].barrier_class,
            bazel_delta::mq_impact::BarrierClass::Structural
        );

        // C02 / F-02 + N01 (P0.1): newly added file absent on clean `base_sha` checkout MUST
        // emit `//lib:all` AND reach cross-package forwarding consumer `//consumer:uses_glob_fg`!
        let cfg_no_suite = bazel_delta::mq_impact::MqImpactConfig {
            universe: vec!["//...".into()],
            ..Default::default()
        };
        let new_file_res = idx
            .evaluate_mq_batch(
                ws,
                &base_sha,
                &cfg_no_suite,
                &[bazel_delta::mq_impact::ImpactChange {
                    id: "new_glob".into(),
                    paths: vec!["lib/src_new.txt".into()],
                    file_changes: vec![],
                }],
                Some("test-cfg"),
            )
            .unwrap();
        assert!(
            new_file_res["new_glob"]
                .affected
                .contains(&"//lib:all".to_string()),
            "{expected_fmt}: brand-new file in glob pkg must emit //lib:all, got {:?}",
            new_file_res["new_glob"]
        );
        assert!(
            new_file_res["new_glob"]
                .verify
                .contains(&"//consumer:uses_glob_fg".to_string()),
            "{expected_fmt} N01: adding lib/src_new.txt must reach cross-package filegroup consumer //consumer:uses_glob_fg, got {:?}",
            new_file_res["new_glob"]
        );
    }
}

/// Real-Bazel + real-Git boundary witness for opt-in `--tree-sha` baselines across a squash-merge
/// and depth-1 clone where the producing ephemeral commit is absent from the local Git ODB:
/// - `index-skr1 --tree-sha` hits `diff --skr1` and `mq-impact --skr1` with 0 Bazel calls
/// - Default commit-addressed `index-skr1` fails closed when the ephemeral commit is absent
/// - `generate-hashes --tree-sha` hits `diff --base-snapshot` (`base_snapshot_hit == true`)
/// - `mq-impact --skr1` enforces `AX-GIT-07` (`ErrorOrTimeout`) when checkout HEAD != `req.base_sha`
#[test]
fn real_bazel_tree_sha_squash_merge_depth1_clone_and_ax_git_07_e2e() {
    if !has_bazel() {
        return;
    }

    let origin_dir = TempDir::new().unwrap();
    let origin = origin_dir.path();
    let _origin_guard = common::BazelShutdownGuard::new(origin);

    let run_git = |dir: &Path, args: &[&str]| -> String {
        let out = Command::new("git")
            .args(["-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"])
            .args(args)
            .current_dir(dir)
            .output()
            .expect("git");
        assert!(
            out.status.success(),
            "git {args:?} failed in {}: {}",
            dir.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };

    run_git(origin, &["init", "-b", "main"]);
    run_git(origin, &["config", "user.email", "test@example.com"]);
    run_git(origin, &["config", "user.name", "Test"]);

    write_file(origin, "MODULE.bazel", "module(name = \"tree_e2e\")\n");
    write_file(origin, "lib/data.txt", "v0\n");
    write_file(
        origin,
        "lib/BUILD.bazel",
        r#"
exports_files(["data.txt"])
filegroup(
    name = "data",
    srcs = ["data.txt"],
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        origin,
        "app/BUILD.bazel",
        r#"
genrule(
    name = "app_gen",
    srcs = ["//lib:data"],
    outs = ["out.txt"],
    cmd = "cp $(location //lib:data) $@",
)
"#,
    );
    run_git(origin, &["add", "."]);
    run_git(origin, &["commit", "-m", "c0"]);
    let c0 = run_git(origin, &["rev-parse", "HEAD"]);

    // Ephemeral branch commit `c_ephem` producing tree `t1`.
    run_git(origin, &["checkout", "-b", "ephem"]);
    write_file(origin, "lib/data.txt", "v1\n");
    run_git(origin, &["add", "."]);
    run_git(origin, &["commit", "-m", "ephemeral merge-queue commit"]);
    let c_ephem = run_git(origin, &["rev-parse", "HEAD"]);
    let t1 = run_git(origin, &["rev-parse", "HEAD^{tree}"]);

    let artifacts = TempDir::new().unwrap();
    let tgr1_tree = artifacts.path().join("rdeps_tree.tgr1.zst");
    let tgr1_commit = artifacts.path().join("rdeps_commit.tgr1.zst");
    let snap_tree = artifacts.path().join("snap_tree.bdlt");
    let bin = env!("CARGO_BIN_EXE_bazel-delta");

    for (args, label) in [
        (
            vec![
                "index-skr1",
                "-w",
                origin.to_str().unwrap(),
                "--tree-sha",
                "--compress",
                "--bazel-arg=--lockfile_mode=off",
                "-o",
                tgr1_tree.to_str().unwrap(),
            ],
            "index-skr1 --tree-sha",
        ),
        (
            vec![
                "index-skr1",
                "-w",
                origin.to_str().unwrap(),
                "--compress",
                "--bazel-arg=--lockfile_mode=off",
                "-o",
                tgr1_commit.to_str().unwrap(),
            ],
            "index-skr1 commit",
        ),
        (
            vec![
                "generate-hashes",
                snap_tree.to_str().unwrap(),
                "-w",
                origin.to_str().unwrap(),
                "--tree-sha",
                "--bazelCommandOptions=--lockfile_mode=off",
            ],
            "generate-hashes --tree-sha",
        ),
    ] {
        let out = Command::new(bin).args(&args).output().expect(label);
        assert!(
            out.status.success(),
            "{label} failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    assert_eq!(
        bazel_delta::baseline::ReverseIndex::read_from_path(&tgr1_tree)
            .unwrap()
            .baseline_sha(),
        t1
    );
    assert_eq!(
        bazel_delta::baseline::ReverseIndex::read_from_path(&tgr1_commit)
            .unwrap()
            .baseline_sha(),
        c_ephem
    );
    let loaded_snap = bazel_delta::snapshot::Snapshot::read_from_path(&snap_tree).unwrap();
    assert_eq!(
        loaded_snap.provenance.as_ref().unwrap().base_sha,
        t1
    );

    // Squash-merge into `main` as `c_squash` (distinct commit SHA, identical tree `t1`).
    run_git(origin, &["checkout", &c0]);
    run_git(origin, &["checkout", "-B", "main"]);
    write_file(origin, "lib/data.txt", "v1\n");
    run_git(origin, &["add", "."]);
    run_git(origin, &["commit", "-m", "squash commit on main"]);
    let c_squash = run_git(origin, &["rev-parse", "HEAD"]);
    assert_ne!(c_squash, c_ephem);
    assert_eq!(run_git(origin, &["rev-parse", "HEAD^{tree}"]), t1);

    // Depth-1 clone of `main` (`--no-local` works portably on all OSes and truly omits `c_ephem`).
    let clone_parent = TempDir::new().unwrap();
    let clone_ws = clone_parent.path().join("ws");
    let clone_out = Command::new("git")
        .args([
            "clone",
            "--no-local",
            "--depth=1",
            "--branch",
            "main",
            origin.to_str().unwrap(),
            clone_ws.to_str().unwrap(),
        ])
        .output()
        .expect("git clone --no-local --depth=1");
    assert!(
        clone_out.status.success(),
        "clone failed: {}",
        String::from_utf8_lossy(&clone_out.stderr)
    );
    // Directly confirm `c_ephem` is absent from the clone ODB while `t1` IS present!
    assert_eq!(bazel_delta::git::resolve_stored_git_object(&clone_ws, &c_ephem), None);
    assert!(bazel_delta::git::resolve_stored_git_object(&clone_ws, &t1).is_some());
    let _clone_guard = common::BazelShutdownGuard::new(&clone_ws);
    run_git(&clone_ws, &["config", "user.email", "test@example.com"]);
    run_git(&clone_ws, &["config", "user.name", "Test"]);

    // Make a PR commit `c_pr` editing `lib/data.txt`.
    write_file(&clone_ws, "lib/data.txt", "v2\n");
    run_git(&clone_ws, &["add", "."]);
    run_git(&clone_ws, &["commit", "-m", "pr edit"]);
    let c_pr = run_git(&clone_ws, &["rev-parse", "HEAD"]);

    // 1. Tree-addressed TGR1 resolves `c_squash..c_pr` with 0 Bazel calls!
    let diff_tree = Command::new(bin)
        .args([
            "diff",
            "-w",
            clone_ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &c_squash,
            "--head",
            &c_pr,
            "--skr1",
            tgr1_tree.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("diff tree tgr1");
    assert!(
        diff_tree.status.success(),
        "tree-addressed TGR1 diff failed:\n{}",
        String::from_utf8_lossy(&diff_tree.stderr)
    );
    let diff_tree_json: serde_json::Value = serde_json::from_slice(&diff_tree.stdout).unwrap();
    assert_eq!(diff_tree_json["skr1_fast_path"], serde_json::Value::Bool(true));
    let targets: Vec<&str> = diff_tree_json["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        targets.contains(&"//app:app_gen"),
        "expected //app:app_gen from tree-addressed TGR1, got {targets:?}"
    );

    // 2. Commit-addressed TGR1 (`c_ephem` missing from clone) MUST fail closed (falls back to
    //    `/nonexistent/bazel` instead of fabricating tree equivalence).
    let diff_commit = Command::new(bin)
        .args([
            "diff",
            "-w",
            clone_ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &c_squash,
            "--head",
            &c_pr,
            "--skr1",
            tgr1_commit.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("diff commit tgr1");
    assert!(
        !diff_commit.status.success(),
        "commit-addressed TGR1 with evicted ephemeral commit must fail closed to Bazel"
    );

    // 3. Tree-addressed BDLT v4 snapshot matches `c_squash` (`base_snapshot_hit == true`)!
    let diff_snap = Command::new(bin)
        .args([
            "diff",
            "-w",
            clone_ws.to_str().unwrap(),
            "--base",
            &c_squash,
            "--head",
            &c_pr,
            "--base-snapshot",
            snap_tree.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("diff tree snapshot");
    assert!(
        diff_snap.status.success(),
        "tree-addressed BDLT diff failed:\n{}",
        String::from_utf8_lossy(&diff_snap.stderr)
    );
    let diff_snap_json: serde_json::Value = serde_json::from_slice(&diff_snap.stdout).unwrap();
    assert_eq!(
        diff_snap_json["base_snapshot_hit"],
        serde_json::Value::Bool(true),
        "tree-addressed BDLT v4 snapshot must be admitted for squash commit sharing tree"
    );

    // 4. AX-GIT-07 on `mq-impact --skr1`: while checked out at `c_pr`, requesting `base_sha = c_squash`
    //    MUST fail closed (`BarrierClass::ErrorOrTimeout`), NOT run TGR1 against `c_pr`'s filesystem!
    let mq_req = serde_json::json!({
        "schema_version": 1,
        "base_sha": c_squash,
        "changes": [{ "id": "item-1", "paths": ["lib/data.txt"] }]
    });
    let run_mq = |ws_path: &Path| -> serde_json::Value {
        use std::io::Write;
        let mut child = Command::new(bin)
            .args([
                "mq-impact",
                "-w",
                ws_path.to_str().unwrap(),
                "--bazelPath",
                "/nonexistent/bazel",
                "--skr1",
                tgr1_tree.to_str().unwrap(),
            ])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(mq_req.to_string().as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "mq-impact failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let mismatch_resp = run_mq(&clone_ws);
    assert_eq!(mismatch_resp["results"]["item-1"]["mode"], "barrier");
    assert_eq!(
        mismatch_resp["results"]["item-1"]["barrier_class"],
        "error_or_timeout"
    );

    // 5. After checking out `c_squash` (and cleaning Bazel-generated untracked `MODULE.bazel.lock`
    //    from step 3), `mq-impact --skr1` with tree-addressed TGR1 succeeds with 0 Bazel calls!
    run_git(&clone_ws, &["checkout", "-f", &c_squash]);
    run_git(&clone_ws, &["clean", "-fd"]);
    let aligned_resp = run_mq(&clone_ws);
    assert_eq!(aligned_resp["results"]["item-1"]["mode"], "scoped");
    let affected: Vec<&str> = aligned_resp["results"]["item-1"]["affected"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        affected.contains(&"//app:app_gen"),
        "expected //app:app_gen from tree-addressed mq-impact, got {affected:?}"
    );

    // 6. AX-GIT-07 same-tree commit witness (in `origin` where BOTH `c_ephem` and `c_squash`
    //    exist with IDENTICAL tree `t1`): checked out at `c_squash`, requesting commit-valued
    //    `base_sha = c_ephem` MUST STILL fail closed (`ErrorOrTimeout`) even with tree-addressed TGR1!
    run_git(origin, &["checkout", "-f", &c_squash]);
    let same_tree_req = serde_json::json!({
        "schema_version": 1,
        "base_sha": c_ephem,
        "changes": [{ "id": "same-tree", "paths": ["lib/data.txt"] }]
    });
    let mut child = Command::new(bin)
        .args([
            "mq-impact",
            "-w",
            origin.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--skr1",
            tgr1_tree.to_str().unwrap(),
        ])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        child
            .stdin
            .take()
            .unwrap()
            .write_all(same_tree_req.to_string().as_bytes())
            .unwrap();
    }
    let st_out = child.wait_with_output().unwrap();
    assert!(st_out.status.success(), "{}", String::from_utf8_lossy(&st_out.stderr));
    let st_resp: serde_json::Value = serde_json::from_slice(&st_out.stdout).unwrap();
    assert_eq!(st_resp["results"]["same-tree"]["mode"], "barrier");
    assert_eq!(
        st_resp["results"]["same-tree"]["barrier_class"],
        "error_or_timeout"
    );
}

/// Round 3 Real-Bazel adversarial witnesses:
/// 1. Deleting a `glob()`ed source file with a `--tree-sha` `BDLT` v4 snapshot across a squash-merge
///    (`base_snapshot_hit == true` AND consumer `//app:app_gen` is selected, never dropped!).
/// 2. Real stale **tree-to-tree** drift (`stored_tree T0 -> target_tree T1 -> pr T2`, both `T0`
///    and `T1` present in repo) exercising `TGR1` stale-drift widening with 0 Bazel calls!
/// 3. Real submodule gitlink (`160000`) bump triggers full rebuild (`//...` +
///    `gitlink_submodule_change`) in BOTH `diff --skr1` AND live Bazel `diff`!
#[test]
fn real_bazel_round3_gitlink_deleted_glob_tree_snap_and_stale_tree_drift() {
    if !has_bazel() {
        return;
    }

    let ws_dir = TempDir::new().unwrap();
    let ws = ws_dir.path();
    let _guard = common::BazelShutdownGuard::new(ws);

    let sub_dir = TempDir::new().unwrap();
    let sub = sub_dir.path();

    let run_git = |dir: &Path, args: &[&str]| -> String {
        let out = Command::new("git")
            .args(["-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"])
            .args(args)
            .current_dir(dir)
            .output()
            .expect("git");
        assert!(
            out.status.success(),
            "git {args:?} failed in {}: {}",
            dir.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };

    run_git(sub, &["init", "-b", "main"]);
    run_git(sub, &["config", "user.email", "t@e.com"]);
    run_git(sub, &["config", "user.name", "T"]);
    write_file(sub, "inc.h", "#define V 1\n");
    run_git(sub, &["add", "."]);
    run_git(sub, &["commit", "-m", "sub1"]);
    let sub_c1 = run_git(sub, &["rev-parse", "HEAD"]);
    write_file(sub, "inc.h", "#define V 2\n");
    run_git(sub, &["add", "."]);
    run_git(sub, &["commit", "-m", "sub2"]);
    let sub_c2 = run_git(sub, &["rev-parse", "HEAD"]);

    run_git(ws, &["init", "-b", "main"]);
    run_git(ws, &["config", "user.email", "t@e.com"]);
    run_git(ws, &["config", "user.name", "T"]);
    write_file(ws, "MODULE.bazel", "module(name = \"r3_e2e\")\n");
    write_file(ws, "lib/a.txt", "alpha\n");
    write_file(ws, "lib/b.txt", "beta\n");
    write_file(ws, "other/x.txt", "x0\n");
    write_file(
        ws,
        "lib/BUILD.bazel",
        r#"
filegroup(
    name = "txts",
    srcs = glob(["*.txt"]),
    visibility = ["//visibility:public"],
)
"#,
    );
    write_file(
        ws,
        "other/BUILD.bazel",
        r#"
genrule(
    name = "other_gen",
    srcs = ["x.txt"],
    outs = ["x.out"],
    cmd = "cp $(location x.txt) $@",
)
"#,
    );
    write_file(
        ws,
        "app/BUILD.bazel",
        r#"
genrule(
    name = "app_gen",
    srcs = ["//lib:txts"],
    outs = ["app.out"],
    cmd = "cat $(locations //lib:txts) > $@",
)
"#,
    );
    run_git(ws, &["add", "."]);
    run_git(ws, &["commit", "-m", "c0"]);
    let c0 = run_git(ws, &["rev-parse", "HEAD"]);
    let t0 = run_git(ws, &["rev-parse", "HEAD^{tree}"]);

    let artifacts = TempDir::new().unwrap();
    let tgr1_t0 = artifacts.path().join("t0.tgr1.zst");
    let snap_t0 = artifacts.path().join("t0.bdlt");
    let bin = env!("CARGO_BIN_EXE_bazel-delta");

    for (args, label) in [
        (
            vec![
                "index-skr1",
                "-w",
                ws.to_str().unwrap(),
                "--tree-sha",
                "--require-clean-attribution",
                "--compress",
                "--bazel-arg=--lockfile_mode=off",
                "-o",
                tgr1_t0.to_str().unwrap(),
            ],
            "index-skr1 --tree-sha t0",
        ),
        (
            vec![
                "generate-hashes",
                snap_t0.to_str().unwrap(),
                "-w",
                ws.to_str().unwrap(),
                "--tree-sha",
                "--require-clean-attribution",
                "--bazelCommandOptions=--lockfile_mode=off",
            ],
            "generate-hashes --tree-sha t0",
        ),
    ] {
        let out = Command::new(bin).args(&args).output().expect(label);
        assert!(
            out.status.success(),
            "{label} failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 1. Squash-merge commit `c0_sq` sharing IDENTICAL tree `t0`, then PR `c_del` deletes
    //    globbed file `lib/b.txt`: `--base-snapshot snap_t0` MUST hit (`base_snapshot_hit == true`)
    //    AND select `//app:app_gen` (never drop deleted-glob consumers)!
    run_git(ws, &["commit", "--allow-empty", "-m", "squash same tree t0"]);
    let c0_sq = run_git(ws, &["rev-parse", "HEAD"]);
    assert_ne!(c0_sq, c0);
    assert_eq!(run_git(ws, &["rev-parse", "HEAD^{tree}"]), t0);

    fs::remove_file(ws.join("lib/b.txt")).unwrap();
    run_git(ws, &["add", "-A"]);
    run_git(ws, &["commit", "-m", "delete globbed lib/b.txt"]);
    let c_del = run_git(ws, &["rev-parse", "HEAD"]);

    let del_out = Command::new(bin)
        .args([
            "diff",
            "-w",
            ws.to_str().unwrap(),
            "--base",
            &c0_sq,
            "--head",
            &c_del,
            "--base-snapshot",
            snap_t0.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("diff deleted glob with tree snapshot");
    assert!(del_out.status.success(), "{}", String::from_utf8_lossy(&del_out.stderr));
    let del_j: serde_json::Value = serde_json::from_slice(&del_out.stdout).unwrap();
    assert_eq!(del_j["base_snapshot_hit"], serde_json::Value::Bool(true));
    let del_targets: Vec<&str> = del_j["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        del_targets.contains(&"//app:app_gen"),
        "deleted glob with tree-SHA BDLT v4 snapshot must select //app:app_gen, got {del_targets:?}"
    );

    // 2. Stale **tree-to-tree** drift (`stored_tree t0` -> `base c_drift` with tree `t1` -> PR `c_pr`):
    //    `diff --skr1 tgr1_t0` with `/nonexistent/bazel` MUST widen safely with 0 Bazel calls!
    run_git(ws, &["checkout", "-f", &c0]);
    run_git(ws, &["clean", "-fd"]);
    write_file(ws, "other/x.txt", "x1_drifted\n");
    run_git(ws, &["add", "."]);
    run_git(ws, &["commit", "-m", "drift commit t1"]);
    let c_drift = run_git(ws, &["rev-parse", "HEAD"]);
    assert_ne!(run_git(ws, &["rev-parse", "HEAD^{tree}"]), t0);

    write_file(ws, "lib/a.txt", "alpha_pr\n");
    run_git(ws, &["add", "."]);
    run_git(ws, &["commit", "-m", "pr edit after tree drift"]);
    let c_pr = run_git(ws, &["rev-parse", "HEAD"]);

    let stale_tree_out = Command::new(bin)
        .args([
            "diff",
            "-w",
            ws.to_str().unwrap(),
            "--bazelPath",
            "/nonexistent/bazel",
            "--base",
            &c_drift,
            "--head",
            &c_pr,
            "--skr1",
            tgr1_t0.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("stale tree-to-tree TGR1 diff");
    assert!(
        stale_tree_out.status.success(),
        "stale tree-to-tree TGR1 diff failed:\n{}",
        String::from_utf8_lossy(&stale_tree_out.stderr)
    );
    let stale_j: serde_json::Value = serde_json::from_slice(&stale_tree_out.stdout).unwrap();
    assert_eq!(stale_j["skr1_fast_path"], serde_json::Value::Bool(true));
    let stale_targets: Vec<&str> = stale_j["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        stale_targets.contains(&"//app:app_gen") && !stale_targets.contains(&"//other:other_gen"),
        "stale tree-to-tree diff should hit //app:app_gen only, got {stale_targets:?}"
    );

    // 3. Real submodule gitlink (`160000`) bump forces full rebuild (`//...` +
    //    `gitlink_submodule_change`) in BOTH `diff --skr1` AND live Bazel `diff`!
    run_git(ws, &["checkout", "-f", &c0]);
    run_git(ws, &["clean", "-fd"]);
    run_git(
        ws,
        &["update-index", "--add", "--cacheinfo", &format!("160000,{sub_c1},vendor/sub")],
    );
    run_git(ws, &["commit", "-m", "add gitlink"]);
    let c_gl1 = run_git(ws, &["rev-parse", "HEAD"]);
    run_git(
        ws,
        &["update-index", "--cacheinfo", &format!("160000,{sub_c2},vendor/sub")],
    );
    run_git(ws, &["commit", "-m", "bump gitlink"]);
    let c_gl2 = run_git(ws, &["rev-parse", "HEAD"]);

    for (engine, extra_args) in [
        (
            "diff --skr1",
            vec!["--skr1", tgr1_t0.to_str().unwrap(), "--bazelPath", "/nonexistent/bazel"],
        ),
        ("diff live", vec!["--bazelPath", "/nonexistent/bazel"]),
    ] {
        let mut args = vec![
            "diff",
            "-w",
            ws.to_str().unwrap(),
            "--base",
            &c_gl1,
            "--head",
            &c_gl2,
            "--json",
        ];
        args.extend(extra_args);
        let out = Command::new(bin).args(&args).output().expect(engine);
        assert!(
            out.status.success(),
            "{engine} gitlink diff failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let j: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(j["full_rebuild"], serde_json::Value::Bool(true), "{engine}: {j}");
        assert!(
            j["full_rebuild_triggers"]
                .as_array()
                .unwrap()
                .iter()
                .any(|t| t["pattern"].as_str() == Some("gitlink_submodule_change")),
            "{engine}: expected gitlink_submodule_change trigger, got {j}"
        );
    }
}
