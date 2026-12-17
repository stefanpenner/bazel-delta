//! Permanent, well-documented regression tests covering every concrete finding
//! from the Codex (`gpt-6.3-astra`) adversarial review of `bazel-delta`.

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use tempfile::TempDir;

use bazel_delta::bazel::{BazelQueryOptions, discover_default_seeds, query_build_graph};
use bazel_delta::bzlmod::build_external_pushdown_query;
use bazel_delta::graph::BuildGraph;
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

    // Verify that `//...:* + rdeps(..., filter(...my_ext...))` actually matched the external
    // target and did NOT return empty external results.
    let has_ext = graph
        .nodes
        .iter()
        .any(|n| graph.interner.resolve(n.label).contains("my_ext"));
    assert!(has_ext, "pushdown query must match external repo `my_ext`");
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

/// Codex P1 Finding:
/// Editing an imported `.bazelrc` file (`import %workspace%/tools/ci.bazelrc`) can change
/// build flags invisibly if only root `.bazelrc` is seeded. `discover_default_seeds` must
/// recursively follow `import` and `try-import` directives.
#[test]
fn codex_p1_discovers_imported_bazelrc_seeds() {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();

    write_file(
        ws,
        ".bazelrc",
        "import %workspace%/tools/ci.bazelrc\ntry-import %workspace%/tools/missing.bazelrc\n",
    );
    write_file(ws, "tools/ci.bazelrc", "build --copt=-O2\n");

    let seeds = discover_default_seeds(ws);
    assert!(seeds.iter().any(|p| p == Path::new(".bazelrc")));
    assert!(seeds.iter().any(|p| p == Path::new("tools/ci.bazelrc")));
}
