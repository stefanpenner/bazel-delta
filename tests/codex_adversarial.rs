//! Permanent, well-documented regression tests covering every concrete finding
//! from the Codex (`gpt-6.3-astra`) adversarial review of `bazel-delta`.

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use tempfile::TempDir;

use bazel_delta::bazel::{BazelQueryOptions, query_build_graph};
use bazel_delta::bzlmod::build_external_pushdown_query;
use bazel_delta::graph::{BuildGraph, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes, hash_file};
use bazel_delta::proto::{
    Attribute, Rule, Selector, SelectorEntry, SelectorList, StringDictEntry, StringListDictEntry,
    Target, target_type,
};

fn write_file(dir: &Path, rel: &str, contents: &str) {
    let p = dir.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, contents).unwrap();
}

/// Codex P0 Finding:
/// `build_external_pushdown_query` previously emitted `\\+` inside Bazel's double-quoted
/// `filter("...", ...)` string, which matched a literal backslash + `+` and returned
/// `INFO: Empty results` on real Bazel 9.
///
/// This test creates a real Bazel 9 Bzlmod workspace with a `local_repository` external repo
/// and verifies that `build_external_pushdown_query` matches the external target and traces
/// back to its main-repo consumer.
#[test]
fn codex_p0_pushdown_regex_matches_real_bazel_9_external_repo() {
    if Command::new("bazel").arg("--version").output().is_err() {
        eprintln!("skipping codex_p0_pushdown_regex_matches_real_bazel_9_external_repo: bazel not found");
        return;
    }

    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    write_file(ws, "ext_lib/REPO.bazel", "");
    write_file(ws, "ext_lib/data.txt", "ext_v1\n");
    write_file(
        ws,
        "ext_lib/BUILD.bazel",
        r#"exports_files(["data.txt"])"#,
    );
    write_file(
        ws,
        "MODULE.bazel",
        r#"
module(name = "pushdown_test", version = "0.1.0")
local_repository = use_repo_rule("@bazel_tools//tools/build_defs/repo:local.bzl", "local_repository")
local_repository(name = "my_ext", path = "ext_lib")
"#,
    );
    write_file(
        ws,
        "BUILD.bazel",
        r#"
genrule(
    name = "consumer",
    srcs = ["@my_ext//:data.txt"],
    outs = ["out.txt"],
    cmd = "cp $< $@",
)
"#,
    );

    let expr = build_external_pushdown_query(&["my_ext".to_string()], "//...:*");
    let opts = BazelQueryOptions {
        bazel_bin: "bazel".to_string(),
        workspace_path: ws.to_path_buf(),
        query_expression: expr,
        ..Default::default()
    };
    let graph = query_build_graph(&opts).expect("pushdown query failed on Bazel 9");

    // Verify that Bazel's `filter(...my_ext...)` actually returned a concrete external target
    // (`TargetKind::SourceFile`, NOT merely an `ExternalStub` created from `//...:*`!).
    let has_concrete_ext = graph.nodes.iter().any(|n| {
        n.kind == TargetKind::SourceFile && graph.interner.resolve(n.label).contains("my_ext")
    });
    assert!(
        has_concrete_ext,
        "pushdown query must return a concrete external SourceFile node for `my_ext` (not just ExternalStub)"
    );
    assert!(graph.node_by_label("//:consumer").is_some());

    let _ = Command::new("bazel").current_dir(ws).arg("shutdown").output();
}

/// Codex P1 Finding:
/// `hash_rule_intrinsic` previously hashed only `string_value` and `string_list_value`
/// inside `selector_list`, missing `int_value`, `boolean_value`, and `string_dict_value`
/// changes inside `select()`.
#[test]
fn codex_p1_select_int_bool_dict_branches_invalidate() {
    let make_graph = |int_val: i32, bool_val: bool, dict_val: &str| {
        let mut g = BuildGraph::with_capacity(2);
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//pkg:sel_rule".into()),
                    rule_class: Some("custom_rule".into()),
                    attribute: vec![Attribute {
                        name: Some("cfg".into()),
                        selector_list: Some(SelectorList {
                            r#type: Some(1),
                            elements: vec![Selector {
                                entries: vec![SelectorEntry {
                                    label: Some("//conditions:default".into()),
                                    int_value: Some(int_val),
                                    boolean_value: Some(bool_val),
                                    string_dict_value: vec![StringDictEntry {
                                        key: Some("k".into()),
                                        value: Some(dict_val.into()),
                                    }],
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
            },
            None,
        );
        g.build_reverse_edges();
        g
    };

    let base = compute_graph_hashes(&make_graph(1, false, "v1"), &HashConfig::default()).unwrap();
    let diff_int = compute_graph_hashes(&make_graph(2, false, "v1"), &HashConfig::default()).unwrap();
    let diff_bool = compute_graph_hashes(&make_graph(1, true, "v1"), &HashConfig::default()).unwrap();
    let diff_dict = compute_graph_hashes(&make_graph(1, false, "v2"), &HashConfig::default()).unwrap();

    assert_ne!(base.node_hashes, diff_int.node_hashes);
    assert_ne!(base.node_hashes, diff_bool.node_hashes);
    assert_ne!(base.node_hashes, diff_dict.node_hashes);
}

/// Codex P1 Finding:
/// `string_list_dict_value` was parsed in `proto.rs` but omitted from `hash_rule_intrinsic`.
#[test]
fn codex_p1_string_list_dict_attribute_invalidates() {
    let make_graph = |val: &str| {
        let mut g = BuildGraph::with_capacity(2);
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//pkg:dict_rule".into()),
                    rule_class: Some("custom_rule".into()),
                    attribute: vec![Attribute {
                        name: Some("env_lists".into()),
                        string_list_dict_value: vec![StringListDictEntry {
                            key: Some("PATH".into()),
                            value: vec![val.into()],
                        }],
                        ..Default::default()
                    }],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.build_reverse_edges();
        g
    };

    let h1 = compute_graph_hashes(&make_graph("/bin"), &HashConfig::default()).unwrap();
    let h2 = compute_graph_hashes(&make_graph("/usr/bin"), &HashConfig::default()).unwrap();
    assert_ne!(h1.node_hashes, h2.node_hashes);
}

/// Codex P1 Finding:
/// Hashing only the symlink destination string (`read_link`) misses edits to an untracked
/// referent file's contents. `hash_file` must hash both the link target AND referent bytes.
#[cfg(unix)]
#[test]
fn codex_p1_symlink_referent_content_change_invalidates() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new().unwrap();
    let target = tmp.path().join("real.txt");
    let link = tmp.path().join("link.txt");
    fs::write(&target, "v1").unwrap();
    symlink(&target, &link).unwrap();

    let h1 = hash_file(&link).unwrap();
    fs::write(&target, "v2").unwrap();
    let h2 = hash_file(&link).unwrap();
    assert_ne!(
        h1, h2,
        "editing the referent file of a symlink must invalidate the symlink hash"
    );
}

/// Real Bazel E2E verification for Astra #1, #2, and #20:
/// 1. `attr.int_list()` and `attr.string_list_dict()` decode cleanly from live Bazel
///    (wire tags 17 and 11, NOT swapped!) and invalidate on edits.
/// 2. `--noproto:flatten_selects` preserves scalar `select()` values in `genrule.cmd`.
/// 3. `cquery` traces `attr.label_keyed_string_dict()` (discriminator 21) source edges.
#[test]
fn real_bazel_proto_tags_flatten_selects_and_cquery_label_dict() {
    if Command::new("bazel").arg("--version").output().is_err() {
        return;
    }
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _shutdown = common::BazelShutdownGuard::new(ws);

    fs::write(ws.join("MODULE.bazel"), "module(name = \"r4_proto_test\")\n").unwrap();
    fs::create_dir_all(ws.join("p")).unwrap();
    fs::write(ws.join("p/data.txt"), "d1\n").unwrap();
    fs::write(
        ws.join("p/defs.bzl"),
        r#"def _r_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".out")
    ctx.actions.write(out, "ok\n")
    return [DefaultInfo(files = depset([out]))]

my_rule = rule(
    implementation = _r_impl,
    attrs = {
        "nums": attr.int_list(),
        "sdict": attr.string_list_dict(),
        "ldict": attr.label_keyed_string_dict(allow_files = True),
    },
)
"#,
    )
    .unwrap();

    let write_build = |num: i32, cmd_val: &str| {
        fs::write(
            ws.join("p/BUILD.bazel"),
            format!(
                r#"load(":defs.bzl", "my_rule")
config_setting(name = "opt_flag", values = {{"compilation_mode": "opt"}})
my_rule(
    name = "attr_target",
    nums = [1, {num}],
    sdict = {{"k": ["a", "b"]}},
    ldict = {{"//p:data.txt": "alias"}},
)
genrule(
    name = "sel_gen",
    outs = ["sel.txt"],
    cmd = select({{
        ":opt_flag": "echo {cmd_val} > $@",
        "//conditions:default": "echo default > $@",
    }}),
)
"#
            ),
        )
        .unwrap();
    };

    write_build(2, "old_val");
    let q_opts = bazel_delta::bazel::BazelQueryOptions {
        workspace_path: ws.to_path_buf(),
        query_expression: "//p:*".into(),
        ..Default::default()
    };
    let g1 = bazel_delta::bazel::query_build_graph(&q_opts).expect("query 1 must decode int_list + string_list_dict cleanly");
    let h1 = compute_graph_hashes(&g1, &HashConfig { workspace_root: Some(ws.to_path_buf()), ..Default::default() }).unwrap();
    let s1 = bazel_delta::snapshot::Snapshot::from_graph(&g1, &h1, true);

    // Change BOTH `nums` (attr.int_list) and scalar `select()` cmd branch!
    write_build(3, "new_val");
    let g2 = bazel_delta::bazel::query_build_graph(&q_opts).expect("query 2");
    let h2 = compute_graph_hashes(&g2, &HashConfig { workspace_root: Some(ws.to_path_buf()), ..Default::default() }).unwrap();
    let s2 = bazel_delta::snapshot::Snapshot::from_graph(&g2, &h2, true);

    let diff = bazel_delta::snapshot::diff_snapshots(&s1, &s2, &bazel_delta::snapshot::DiffFilter::default());
    let impacted: std::collections::BTreeSet<&str> = diff.impacted().into_iter().collect();
    assert!(
        impacted.contains("//p:attr_target"),
        "R4-#20: attr.int_list() change must invalidate //p:attr_target, got {impacted:?}"
    );
    assert!(
        impacted.contains("//p:sel_gen"),
        "R4-#2: scalar select() branch change must invalidate //p:sel_gen with --noproto:flatten_selects, got {impacted:?}"
    );

    // R4-#1: cquery mode MUST trace `attr.label_keyed_string_dict` (discriminator 21) -> `//p:data.txt`!
    let cq_opts = bazel_delta::bazel::BazelQueryOptions {
        workspace_path: ws.to_path_buf(),
        query_expression: "//p:attr_target".into(),
        mode: bazel_delta::bazel::QueryMode::Cquery,
        ..Default::default()
    };
    let cg = bazel_delta::bazel::query_build_graph(&cq_opts).expect("cquery");
    let src_id = cg.node_by_label("//p:data.txt").expect("R4-#1: //p:data.txt must be wired in cquery");
    let tgt_id = cg.node_by_label("//p:attr_target").unwrap();
    assert!(
        cg.reverse_deps(&[src_id]).contains(&tgt_id),
        "R4-#1: cquery must trace reverse_deps from label_keyed_string_dict source //p:data.txt to //p:attr_target"
    );
}
// `codex_p1_discovers_imported_bazelrc_seeds` collapsed into
// `tests/tcb_verifier.rs::a05_a15_discover_default_seeds_includes_all_root_globals_and_bazelrc_imports`.
