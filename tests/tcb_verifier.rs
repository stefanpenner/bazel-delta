//! Mechanical Verifier & Stress-Test Suite for the Isolated Unified Impact TCB (`src/tcb.rs`).
//!
//! Written **Verifier-First** directly against the Post-Codex-Astra Locked Spec (v2) to lock:
//! - TCB isolation (`#[forbid(unsafe_code)]`, zero I/O/FS/process/env/net, <= 500 code LOC)
//! - Every P0/P1 counterexample from the Codex Astra (`gpt-6.3-astra`) adversarial break (A01–A38)
//! - Randomized differential/property stress tests for invariants I1–I5.

mod common;

use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::Path;
use std::process::Command;

use tempfile::TempDir;

use bazel_delta::aquery::{
    FileChange, FileChangeKind, IndexedAction, InvertedActionIndex, query_action_index,
};
use bazel_delta::bazel::discover_default_seeds;
use bazel_delta::bzlmod::{BzlmodDigests, build_external_pushdown_query};
use bazel_delta::graph::{BuildGraph, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes, hash_file};
use bazel_delta::mq_impact::{BarrierClass, ImpactChange, ImpactMode, ImpactRequest, MqImpactConfig};
use bazel_delta::proto::{
    Attribute, Configuration, ConfiguredRuleInput, Rule, Selector, SelectorEntry, SelectorList,
    StringDictEntry, Target, target_type,
};
use bazel_delta::skr1::{
    Csr, FEAT_FILE_DEPS, FEAT_TARGET_META, FEAT_WORKSPACE_COMPLETE, Skr1EvalOptions,
    Skr1EvalOutcome, Skr1Index, Skr1Target,
};
use bazel_delta::snapshot::{DiffFilter, Snapshot, SnapshotEntry, SnapshotFormat, try_diff_snapshots};
use bazel_delta::tcb::{
    CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange, MqTargetMeta,
    NodeContentDigest, SccMemberInput, Skr1RawOutcome, TargetFilter, TcbError,
    classify_mq_item, diff_sorted_entries, ext_repo_matches, full_rebuild_patterns,
    hash_merkle_node, hash_merkle_scc, is_root_global, parse_git_status_strict, precheck_mq_path,
    reverse_bfs_graph, target_matches_filter, validate_csr, validate_mq_item_paths,
    validate_sorted_labels,
};
use bazel_delta::tgr1::{Tgr1EvalRequest, Tgr1Index};

// ===========================================================================
// 0. Static TCB Isolation & 10-Minute Human Auditability Lock
// ===========================================================================

#[test]
fn tcb_static_isolation_and_loc_budget_lock() {
    for (rel, max_code_lines) in [("src/tcb.rs", 620usize), ("src/merkle.rs", 280usize)] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
        let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{rel} must exist: {e}"));

        // 1. Must forbid unsafe code at the module root.
        assert!(
            src.contains("#![forbid(unsafe_code)]"),
            "{rel} must forbid unsafe code"
        );

        // 2. Must contain ZERO filesystem, process, env, network, or thread I/O APIs.
        let non_test_src = src.split("#[cfg(test)]").next().unwrap_or(&src);
        for forbidden in [
            "std::fs",
            "std::process",
            "std::env",
            "std::net",
            "std::io::File",
            "Command::new",
            "unsafe ",
            "unsafe{",
        ] {
            assert!(
                !non_test_src.contains(forbidden),
                "{rel} violates pure TCB isolation: found forbidden token `{forbidden}`"
            );
        }

        // 3. Anti-cramming line-width lock (rustfmt-clean readability) + code LOC lock.
        let mut code_lines = 0usize;
        let mut in_block_comment = false;
        for (lineno, line) in non_test_src.lines().enumerate() {
            assert!(
                line.len() <= 110,
                "{rel}:{} exceeds 110-char readability limit ({} chars) — no horizontal cramming!",
                lineno + 1,
                line.len()
            );
            let t = line.trim();
            if t.is_empty() {
                continue;
            }
            if in_block_comment {
                if t.contains("*/") {
                    in_block_comment = false;
                }
                continue;
            }
            if t.starts_with("/*") {
                if !t.contains("*/") {
                    in_block_comment = true;
                }
                continue;
            }
            if t.starts_with("//") {
                continue;
            }
            code_lines += 1;
        }
        assert!(
            code_lines <= max_code_lines,
            "{rel} exceeded 10-minute audit budget: {code_lines} code lines (limit {max_code_lines})"
        );
    }
}

// ===========================================================================
// 1. T1: Canonical Path, Cumulative Effects, Status Strictness & External Repos
// ===========================================================================

#[test]
fn a04_canonical_path_rejects_traversal_and_preserves_whitespace() {
    // Reject empty, absolute, traversal, NUL, trailing slash, empty segments.
    for bad in [
        "",
        "/",
        "/etc/passwd",
        "p/../MODULE.bazel",
        "../MODULE.bazel",
        "..",
        ".",
        "p/./x",
        "p//x",
        "p/x/",
        "p/\0x",
    ] {
        assert!(
            CanonicalPath::parse(bad).is_err(),
            "must reject non-canonical path `{bad:?}`"
        );
    }

    // Normalize leading `./` and Windows `\`, while preserving filename whitespace.
    assert_eq!(CanonicalPath::parse("././p/x").unwrap().as_str(), "p/x");
    assert_eq!(CanonicalPath::parse(r"p\sub\x.rs").unwrap().as_str(), "p/sub/x.rs");
    let trail_ws = CanonicalPath::parse("p/x ").unwrap();
    let plain = CanonicalPath::parse("p/x").unwrap();
    assert_ne!(trail_ws, plain, "must preserve distinct trailing whitespace");
    let lead_ws = CanonicalPath::parse(" p/x").unwrap();
    assert_ne!(lead_ws, plain, "must preserve distinct leading whitespace");
}

#[test]
fn a08_strict_git_status_rejects_unknown_and_unexpanded_renames() {
    assert_eq!(parse_git_status_strict(Some(b'A')).unwrap(), ChangeKind::Added);
    assert_eq!(parse_git_status_strict(Some(b'M')).unwrap(), ChangeKind::Modified);
    assert_eq!(parse_git_status_strict(Some(b'D')).unwrap(), ChangeKind::Deleted);
    assert_eq!(parse_git_status_strict(Some(b'T')).unwrap(), ChangeKind::TypeChanged);
    // Unexpanded rename or unknown status byte MUST fail closed (never coerce to Modified).
    assert!(parse_git_status_strict(Some(b'R')).is_err());
    assert!(parse_git_status_strict(Some(b'C')).is_err());
    assert!(parse_git_status_strict(Some(b'?')).is_err());
    assert!(parse_git_status_strict(None).is_err());
}

#[test]
fn a05_root_global_is_root_relative_and_honors_bazelrc_imports() {
    let extra = vec!["tools/ci.opts".to_string(), "rbe/**".to_string()];
    assert!(is_root_global("MODULE.bazel", &extra));
    assert!(is_root_global("REPO.bazel", &extra));
    assert!(is_root_global("WORKSPACE.bzlmod", &extra));
    assert!(is_root_global(".bazelrc", &extra));
    assert!(is_root_global(".bazelrc.ci", &extra));
    assert!(is_root_global("tools/ci.opts", &extra));
    assert!(is_root_global("rbe/custom/flags.cfg", &extra));
    // Subpackage MODULE.bazel is NOT the workspace root MODULE.bazel!
    assert!(!is_root_global("examples/nested/MODULE.bazel", &[]));
    // MODULE.bazel.lock is handled separately as Lockfile, NOT root global!
    assert!(!is_root_global("MODULE.bazel.lock", &[]));
}

#[test]
fn a10_pushdown_regex_is_sound_superset_of_ext_repo_matches_stress() {
    // Concrete adversarial corpus from Codex Astra A10 + deterministic fuzzer.
    let changed_repos = [
        "foo",
        "rules_cc",
        "rules_rust",
        "crates__serde-1.0.219",
        "abseil-cpp",
        "my.repo",
    ];
    let canonical_names = [
        "foo",
        "foo+",
        "foo~1",
        "foo~1.2.3",
        "m++ext+foo",
        "m~ext~foo",
        "m+ext~foo",
        "m~ext+foo",
        "m+foo+bar",
        "my_foo",
        "foobar",
        "rules_cc+",
        "rules_cc~0.0.9",
        "rules_rust++crate+crates__serde-1.0.219",
        "rules_rust~override~crates__serde-1.0.219",
        "abseil-cpp+",
        "my.repo+",
        "other+my.repo",
        "other~my.repo",
        "not_my.repo",
    ];

    for changed in changed_repos {
        let query = build_external_pushdown_query(&[changed.to_string()], "//...:*");
        // Extract regex between `filter("` and `", deps(`.
        let start = query.find("filter(\"").expect("pushdown query must contain filter") + 8;
        let end = query[start..].find("\", deps(").unwrap() + start;
        let regex_str = &query[start..end];

        for canonical in canonical_names {
            let label = format!("@@{canonical}//:x");
            let matcher_hit = ext_repo_matches(canonical, changed);
            let regex_hit = simple_pushdown_regex_accepts(regex_str, &label);
            if matcher_hit {
                assert!(
                    regex_hit,
                    "A10 VIOLATION: ext_repo_matches({canonical:?}, {changed:?}) == true, \
                     but pushdown regex `{regex_str}` REJECTED `{label}`!"
                );
            }
        }
    }

    // Randomized stress over 2,000 generated canonical spellings.
    let mut rng = 0x5EED_CAFE_1234_5678u64;
    let alphabet = ["a", "b", "foo", "bar", "ext", "1.0", "my_foo", "x.y"];
    let seps = ["+", "++", "~", "+~", "~+"];
    for _ in 0..2000 {
        let changed = alphabet[next_u64(&mut rng) as usize % alphabet.len()];
        let seg_count = 1 + (next_u64(&mut rng) as usize % 4);
        let mut canonical = String::new();
        for s in 0..seg_count {
            if s > 0 {
                canonical.push_str(seps[next_u64(&mut rng) as usize % seps.len()]);
            }
            canonical.push_str(alphabet[next_u64(&mut rng) as usize % alphabet.len()]);
        }
        if next_u64(&mut rng) % 2 == 0 {
            canonical.push('+');
        }
        if ext_repo_matches(&canonical, changed) {
            let query = build_external_pushdown_query(&[changed.to_string()], "//...:*");
            let start = query.find("filter(\"").unwrap() + 8;
            let end = query[start..].find("\", deps(").unwrap() + start;
            let regex_str = &query[start..end];
            let label = format!("@@{canonical}//:t");
            assert!(
                simple_pushdown_regex_accepts(regex_str, &label),
                "fuzz A10 violation: canonical={canonical} changed={changed} regex={regex_str}"
            );
        }
    }
}

/// Exact evaluator for Bazel pushdown regexes of the form
/// `^@@([^/]*[+~])?(<alt>)([+~][^/]*)?//` (no regex crate dependency needed!).
fn simple_pushdown_regex_accepts(regex_str: &str, label: &str) -> bool {
    let prefix = "^@@([^/]*[+~])?(";
    let suffix = ")([+~][^/]*)?//";
    let Some(rest) = regex_str.strip_prefix(prefix) else {
        panic!("unexpected pushdown regex prefix: {regex_str}");
    };
    let Some(alt_str) = rest.strip_suffix(suffix) else {
        panic!("unexpected pushdown regex suffix: {regex_str}");
    };
    let Some(lbl_rest) = label.strip_prefix("@@") else {
        return false;
    };
    let Some((repo, _)) = lbl_rest.split_once("//") else {
        return false;
    };
    if repo.contains('/') {
        return false;
    }
    let alts: Vec<String> = alt_str
        .split('|')
        .map(|a| a.replace(r"\.", ".").replace(r"\+", "+").replace(r"\-", "-"))
        .collect();
    for alt in alts {
        // Match `([^/]*[+~])?{alt}([+~][^/]*)?` over `repo`.
        let mut search_from = 0usize;
        while let Some(rel) = repo[search_from..].find(&alt) {
            let pos = search_from + rel;
            let end = pos + alt.len();
            let left_ok = pos == 0
                || matches!(repo.as_bytes()[pos - 1], b'+' | b'~');
            let right_ok = end == repo.len()
                || matches!(repo.as_bytes()[end], b'+' | b'~');
            if left_ok && right_ok {
                return true;
            }
            search_from = pos + 1;
        }
    }
    false
}

#[test]
fn a11_bzlmod_digest_for_repo_folds_all_applicable_identities() {
    let lock_v1 = br#"{
        "lockFileVersion": 11,
        "registryFileHashes": {
            "https://bcr.bazel.build/modules/m/1.0.0/MODULE.bazel": "aaa"
        },
        "moduleExtensions": {
            "//:ext.bzl%ext": {
                "general": {
                    "generatedRepoSpecs": {
                        "foo": {"bzlFile": "//:r.bzl", "ruleClassName": "r", "attributes": {"v": "1"}}
                    }
                }
            }
        }
    }"#;
    // Change ONLY `m` while leaving `foo` unchanged.
    let lock_v2 = br#"{
        "lockFileVersion": 11,
        "registryFileHashes": {
            "https://bcr.bazel.build/modules/m/1.0.0/MODULE.bazel": "bbb"
        },
        "moduleExtensions": {
            "//:ext.bzl%ext": {
                "general": {
                    "generatedRepoSpecs": {
                        "foo": {"bzlFile": "//:r.bzl", "ruleClassName": "r", "attributes": {"v": "1"}}
                    }
                }
            }
        }
    }"#;
    let d1 = BzlmodDigests::try_from_lockfile_bytes(lock_v1).unwrap();
    let d2 = BzlmodDigests::try_from_lockfile_bytes(lock_v2).unwrap();
    assert_ne!(
        d1.digest_for_repo("m++ext+foo"),
        d2.digest_for_repo("m++ext+foo"),
        "A11: changing `m` must change combined digest for `m++ext+foo` even when `foo` is unchanged"
    );
}

// ===========================================================================
// 2. T2: Strict Lockfile Semantics & Malformed JSON Rejection (A12, A13, A14)
// ===========================================================================

#[test]
fn a12_a13_a14_lockfile_strict_attribution_and_formatting_only() {
    // A13: Malformed `registryFileHashes` (non-object) MUST fail closed (`Err`), NOT skip!
    assert!(BzlmodDigests::try_from_lockfile_bytes(br#"{"registryFileHashes": 1}"#).is_err());
    assert!(BzlmodDigests::try_from_lockfile_bytes(br#"{"moduleExtensions": 42}"#).is_err());
    assert!(
        BzlmodDigests::try_from_lockfile_bytes(
            br#"{"registryFileHashes": {"https://bcr.bazel.build/modules/a/1.0/MODULE.bazel": 123}}"#
        )
        .is_err()
    );

    // A12: `lockFileVersion` delta forces `diff_changed_repos_strict` -> None (Global).
    let d_v20 = BzlmodDigests::try_from_lockfile_bytes(br#"{"lockFileVersion": 20}"#).unwrap();
    let d_v21 = BzlmodDigests::try_from_lockfile_bytes(br#"{"lockFileVersion": 21}"#).unwrap();
    assert!(d_v20.diff_changed_repos_strict(&d_v21).is_none());

    // A14: Formatting-only lockfile change yields `Exact([])` (valid empty semantic delta)
    // while `bytes_changed: true` still seeds raw `MODULE.bazel.lock` action consumers!
    let d_compact = BzlmodDigests::try_from_lockfile_bytes(br#"{"lockFileVersion":1}"#).unwrap();
    let d_spaced = BzlmodDigests::try_from_lockfile_bytes(br#"{ "lockFileVersion": 1 }"#).unwrap();
    assert_eq!(d_compact.diff_changed_repos_strict(&d_spaced), Some(vec![]));
}

// ===========================================================================
// 3. T3: Injective Merkle Node/SCC Hashing, Multi-Config, Intrinsic & Snapshot
// ===========================================================================

#[test]
fn a16_scc_hash_captures_internal_and_external_topology() {
    let seed = [1u8; 32];
    let global = [2u8; 32];
    let h_a = [10u8; 32];
    let h_b = [20u8; 32];
    let h_c = [30u8; 32];
    let h_x = [99u8; 32];

    // Counterexample 1: A->B->C->A vs adding internal edge A->C.
    let base_scc = vec![
        SccMemberInput {
            label: "//p:a",
            intrinsic_hash: &h_a,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:b"],
            external_deps: &[],
        },
        SccMemberInput {
            label: "//p:b",
            intrinsic_hash: &h_b,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:c"],
            external_deps: &[],
        },
        SccMemberInput {
            label: "//p:c",
            intrinsic_hash: &h_c,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:a"],
            external_deps: &[],
        },
    ];
    let head_scc = vec![
        SccMemberInput {
            label: "//p:a",
            intrinsic_hash: &h_a,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:b", "//p:c"],
            external_deps: &[],
        },
        SccMemberInput {
            label: "//p:b",
            intrinsic_hash: &h_b,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:c"],
            external_deps: &[],
        },
        SccMemberInput {
            label: "//p:c",
            intrinsic_hash: &h_c,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:a"],
            external_deps: &[],
        },
    ];
    let out_base = hash_merkle_scc(&seed, &global, &base_scc);
    let out_head = hash_merkle_scc(&seed, &global, &head_scc);
    assert_eq!(out_base.len(), 3, "A16: SCC output must include all 3 members");
    assert_eq!(out_head.len(), 3, "A16: SCC output must include all 3 members");
    for (b, h) in out_base.iter().zip(out_head.iter()) {
        assert_eq!(b.0, h.0);
        assert_ne!(b.1, h.1, "A16: adding internal SCC edge A->C must change hash of {}", b.0);
    }

    // Counterexample 2: A<->B, A->X vs A<->B, B->X.
    let x_dep = [("//p:x", h_x)];
    let ext_a = vec![
        SccMemberInput {
            label: "//p:a",
            intrinsic_hash: &h_a,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:b"],
            external_deps: &x_dep,
        },
        SccMemberInput {
            label: "//p:b",
            intrinsic_hash: &h_b,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:a"],
            external_deps: &[],
        },
    ];
    let ext_b = vec![
        SccMemberInput {
            label: "//p:a",
            intrinsic_hash: &h_a,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:b"],
            external_deps: &[],
        },
        SccMemberInput {
            label: "//p:b",
            intrinsic_hash: &h_b,
            content: NodeContentDigest::None,
            internal_dep_labels: &["//p:a"],
            external_deps: &x_dep,
        },
    ];
    let out_ea = hash_merkle_scc(&seed, &global, &ext_a);
    let out_eb = hash_merkle_scc(&seed, &global, &ext_b);
    for (a, b) in out_ea.iter().zip(out_eb.iter()) {
        assert_ne!(a.1, b.1, "A16: moving external SCC dep X from A to B must change {}", a.0);
    }
}

#[test]
fn a19_dag_merkle_hash_includes_node_identity_and_global_digest() {
    let seed = [1u8; 32];
    let global_v1 = [2u8; 32];
    let global_v2 = [3u8; 32];
    let intr = [7u8; 32];

    let ha = hash_merkle_node("//p:a", &seed, &global_v1, &intr, NodeContentDigest::None, &[]);
    let hb = hash_merkle_node("//p:b", &seed, &global_v1, &intr, NodeContentDigest::None, &[]);
    assert_ne!(ha, hb, "A19: distinct labels with identical intrinsic hash must produce distinct digests");

    let hp1 = hash_merkle_node("//p:parent", &seed, &global_v1, &intr, NodeContentDigest::None, &[ha]);
    let hp2 = hash_merkle_node("//p:parent", &seed, &global_v1, &intr, NodeContentDigest::None, &[hb]);
    assert_ne!(hp1, hp2, "A19: rewiring parent from A to B must change parent hash");

    let hg2 = hash_merkle_node("//p:a", &seed, &global_v2, &intr, NodeContentDigest::None, &[]);
    assert_ne!(ha, hg2, "A12: changing bzlmod global_digest must change node hash");
}

#[test]
fn a17_cquery_duplicate_configs_do_not_xor_cancel() {
    let make_graph = |opt_val: &str| {
        let mut g = BuildGraph::with_capacity(4);
        let cfg = Configuration {
            id: Some(1),
            checksum: Some("cfg_same".into()),
            mnemonic: Some("k8-fastbuild".into()),
            ..Default::default()
        };
        let rule = |val: &str| Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//p:lib".into()),
                rule_class: Some("cc_library".into()),
                attribute: vec![Attribute {
                    name: Some("copts".into()),
                    string_list_value: vec![val.into()],
                    ..Default::default()
                }],
                ..Default::default()
            }),
            ..Default::default()
        };
        // Feed TWO identical configured records (previously XORed to [0; 32]!).
        g.ingest_configured_target(rule(opt_val), Some(&cfg), None, None);
        g.ingest_configured_target(rule(opt_val), Some(&cfg), None, None);
        g.build_reverse_edges();
        g
    };

    let g1 = make_graph("-O0");
    let g2 = make_graph("-O2");
    let h1 = compute_graph_hashes(&g1, &HashConfig::default()).unwrap();
    let h2 = compute_graph_hashes(&g2, &HashConfig::default()).unwrap();
    let id1 = g1.node_by_label("//p:lib").unwrap();
    let id2 = g2.node_by_label("//p:lib").unwrap();
    assert_ne!(
        h1.node_hashes[id1.0 as usize],
        h2.node_hashes[id2.0 as usize],
        "A17: duplicate configured records must NEVER XOR-cancel intrinsic changes"
    );
}

#[test]
fn a18_intrinsic_rule_hash_has_no_delimiter_collisions() {
    let build_one = |attr: Attribute| {
        let mut g = BuildGraph::with_capacity(2);
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//p:r".into()),
                    rule_class: Some("genrule".into()),
                    attribute: vec![attr],
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
        g.build_reverse_edges();
        g.nodes[g.node_by_label("//p:r").unwrap().0 as usize].intrinsic_hash
    };

    // Dict collision: {"a:b": "c"} vs {"a": "b:c"}
    let d1 = build_one(Attribute {
        name: Some("env".into()),
        string_dict_value: vec![StringDictEntry {
            key: Some("a:b".into()),
            value: Some("c".into()),
        }],
        ..Default::default()
    });
    let d2 = build_one(Attribute {
        name: Some("env".into()),
        string_dict_value: vec![StringDictEntry {
            key: Some("a".into()),
            value: Some("b:c".into()),
        }],
        ..Default::default()
    });
    assert_ne!(d1, d2, "A18: dict key/value delimiter collision!");

    // List collision: ["a\x1fb"] vs ["a", "b"]
    let l1 = build_one(Attribute {
        name: Some("copts".into()),
        string_list_value: vec!["a\x1fb".into()],
        ..Default::default()
    });
    let l2 = build_one(Attribute {
        name: Some("copts".into()),
        string_list_value: vec!["a".into(), "b".into()],
        ..Default::default()
    });
    assert_ne!(l1, l2, "A18: string list delimiter collision!");

    // SelectorEntry is_default_value distinction
    let s1 = build_one(Attribute {
        name: Some("deps".into()),
        selector_list: Some(SelectorList {
            elements: vec![Selector {
                entries: vec![SelectorEntry {
                    label: Some("//conditions:default".into()),
                    is_default_value: Some(true),
                    ..Default::default()
                }],
                ..Default::default()
            }],
            ..Default::default()
        }),
        ..Default::default()
    });
    let s2 = build_one(Attribute {
        name: Some("deps".into()),
        selector_list: Some(SelectorList {
            elements: vec![Selector {
                entries: vec![SelectorEntry {
                    label: Some("//conditions:default".into()),
                    is_default_value: Some(false),
                    ..Default::default()
                }],
                ..Default::default()
            }],
            ..Default::default()
        }),
        ..Default::default()
    });
    assert_ne!(s1, s2, "A18: selector is_default_value must be hashed");
}

#[test]
fn a20_a21_snapshot_rejects_unsorted_tails_duplicates_and_bad_json() {
    // A21: Unsorted tail when base is empty, and duplicate across loop/tail boundary.
    assert!(validate_sorted_labels(["//a:t", "//b:t"]).is_ok());
    assert!(validate_sorted_labels(["//z:t", "//a:t"]).is_err());
    assert!(validate_sorted_labels(["//a:t", "//a:t"]).is_err());

    let e = |lbl: &str, h: u8| SnapshotEntry {
        label: lbl.into(),
        hash: [h; 32],
        kind: bazel_delta::graph::TargetKind::Rule,
        rule_class: "rust_test".into(),
        tags: vec![],
    };
    assert!(
        diff_sorted_entries::<SnapshotEntry>(
            &[],
            &[e("//z:t", 1), e("//a:t", 2)],
            |x| &x.label,
            |x| &x.hash,
            |_| true,
        )
        .is_err(),
        "A21: empty base + unsorted head tail must error"
    );
    assert!(
        diff_sorted_entries::<SnapshotEntry>(
            &[e("//a:t", 1)],
            &[e("//a:t", 1), e("//a:t", 2)],
            |x| &x.label,
            |x| &x.hash,
            |_| true,
        )
        .is_err(),
        "A21: duplicate across merge/tail boundary must error"
    );

    // A20: Duplicate JSON keys and invalid hex MUST be rejected!
    let tmp = TempDir::new().unwrap();
    let dup_json = tmp.path().join("dup.json");
    let valid_hex = "00".repeat(32);
    let valid_hex2 = "11".repeat(32);
    fs::write(
        &dup_json,
        format!(r#"{{"//p:t": "{valid_hex}", "//p:t": "{valid_hex2}"}}"#),
    )
    .unwrap();
    assert!(
        Snapshot::read_from_path(&dup_json).is_err(),
        "A20: duplicate JSON snapshot keys must be rejected"
    );

    let bad_hex_json = tmp.path().join("bad_hex.json");
    fs::write(&bad_hex_json, r#"{"//p:t": "not-a-valid-blake3-hex"}"#).unwrap();
    assert!(
        Snapshot::read_from_path(&bad_hex_json).is_err(),
        "A20: invalid hex digest in JSON snapshot must be rejected"
    );
}

// ===========================================================================
// 4. T4 & T5: CSR/BFS Bounds, Provenance, Partial Overlay, Cumulative Effects,
//    Extensionless Include Shadowing, Suite Coverage & Full-Rebuild Suites
// ===========================================================================

#[test]
fn a23_csr_and_bfs_validate_bounds() {
    assert!(validate_csr("ok", &[0, 1, 2], &[1, 0], 2, 2).is_ok());
    assert!(validate_csr("bad_start", &[1, 2], &[0, 1], 1, 2).is_err());
    assert!(validate_csr("non_mono", &[0, 2, 1], &[0, 1], 2, 2).is_err());
    assert!(validate_csr("oob_edge", &[0, 1], &[99], 1, 2).is_err());
    // Out-of-bounds BFS seed must fail closed instead of silently dropping or panicking.
    assert!(reverse_bfs_graph(&[0, 1, 1], &[1], 2, &[42]).is_err());
    assert_eq!(reverse_bfs_graph(&[0, 1, 1], &[1], 2, &[0]).unwrap(), vec![0, 1]);
}

// Note: `a06_a25_a27_a29_a33_skr1_hardened_invariants` was collapsed into
// `tests/nemesis_model.rs::named_precision_policy_and_migrated_regression_corpus` & `n14_n15_*`.

// ===========================================================================
// 5. T6: Unified TargetFilter, Full-Rebuild Suite Preservation & MQ Policy
// ===========================================================================

#[test]
fn a32_a34_a35_a37_a38_terminal_policy_and_mq_invariants() {
    // A32: Full rebuild with explicit `--include-suite` preserves suite labels alongside `//...`!
    assert_eq!(
        full_rebuild_patterns(&["//ci:matrix".to_string()]),
        vec!["//...".to_string(), "//ci:matrix".to_string()]
    );
    assert_eq!(full_rebuild_patterns(&[]), vec!["//...".to_string()]);

    // A38: Internal wildcard rule-class pattern `rust_*_test` MUST match `rust_unit_test`!
    let rcs = vec!["rust_*_test".to_string()];
    let ex_manual = vec!["manual".to_string()];
    let filter = TargetFilter {
        rule_classes: &rcs,
        include_tags: &[],
        exclude_tags: &ex_manual,
        allow_manual_label: &|lbl| lbl == "//p:suite_manual_test",
        drop_test_suites: false,
    };
    assert!(target_matches_filter("//p:t", "rust_unit_test", &[], &filter));
    assert!(!target_matches_filter("//p:t", "cc_test", &[], &filter));
    assert!(!target_matches_filter(
        "//p:m",
        "rust_unit_test",
        &["manual".to_string()],
        &filter
    ));
    assert!(target_matches_filter(
        "//p:suite_manual_test",
        "rust_unit_test",
        &["manual".to_string()],
        &filter
    ));

    // A34: Conflicting `paths` and `file_changes` MUST be rejected!
    assert!(
        validate_mq_item_paths(
            &["p/x".into(), "p/barrier_input".into()],
            &[("M".into(), "p/x".into())],
        )
        .is_err(),
        "A34: conflicting paths and file_changes must be rejected"
    );
    assert!(
        validate_mq_item_paths(
            &["p/x".into()],
            &[("M".into(), "p/x".into())],
        )
        .is_ok()
    );

    // A35: Root `BUILD.bazel`, `MODULE.bazel.lock`, `.mq.toml`, and brand-new package
    // `new_pkg/BUILD.bazel` MUST all classify as `BarrierClass::Structural`!
    let module_refs: HashSet<String> = ["Cargo.toml".to_string()].into_iter().collect();
    let known_pkg = |p: &str| p == "existing_pkg";
    assert_eq!(
        precheck_mq_path("BUILD.bazel", &[], &[], &module_refs, known_pkg).map(|(c, _)| c),
        Some(BarrierClass::Structural)
    );
    assert_eq!(
        precheck_mq_path("new_pkg/BUILD.bazel", &[], &[], &module_refs, known_pkg).map(|(c, _)| c),
        Some(BarrierClass::Structural)
    );
    assert_eq!(
        precheck_mq_path("existing_pkg/BUILD.bazel", &[], &[], &module_refs, known_pkg),
        None
    );
    assert_eq!(
        precheck_mq_path("MODULE.bazel.lock", &[], &[], &module_refs, known_pkg).map(|(c, _)| c),
        Some(BarrierClass::Structural)
    );
    assert_eq!(
        precheck_mq_path("Cargo.toml", &[], &[], &module_refs, known_pkg).map(|(c, _)| c),
        Some(BarrierClass::ModuleRef)
    );

    // A37 & I2: `test_suite` MUST NEVER leak into `verify` or `affected`,
    // and `mq-barrier` on manual+ignored target MUST STILL trigger `MqBarrierTag`!
    let always: BTreeSet<String> = ["//audit:always_test".to_string()].into_iter().collect();
    let ignored: HashSet<String> = ["//audit:always_test".to_string(), "//p:ignored_test".to_string()]
        .into_iter()
        .collect();
    let wildcards: BTreeSet<String> = BTreeSet::new();

    // Case 1: test_suite marked `is_test: true, is_suite: true` (exact SKR1 bug!) -> excluded!
    let scoped = classify_mq_item(
        None,
        false,
        [
            MqTargetMeta {
                label: "//p:all_tests",
                rule_class: "test_suite",
                is_test: true,
                is_manual: false,
                is_suite: true,
                is_mq_barrier: false,
                is_mq_always_verify: false,
                is_mq_ignore_affected: false,
                in_explicit_suite: false,
            },
            MqTargetMeta {
                label: "//p:unit_test",
                rule_class: "rust_test",
                is_test: true,
                is_manual: false,
                is_suite: false,
                is_mq_barrier: false,
                is_mq_always_verify: false,
                is_mq_ignore_affected: false,
                in_explicit_suite: false,
            },
        ],
        &wildcards,
        &always,
        &ignored,
    );
    assert_eq!(scoped.mode, ImpactMode::Scoped);
    assert!(!scoped.verify.contains(&"//p:all_tests".to_string()), "A37: test_suite leaked into verify!");
    assert!(!scoped.affected.contains(&"//p:all_tests".to_string()), "A37: test_suite leaked into affected!");
    assert!(scoped.verify.contains(&"//p:unit_test".to_string()));
    assert!(scoped.verify.contains(&"//audit:always_test".to_string()));

    // Case 2: manual + ignored + mq-barrier -> MUST still trigger MqBarrierTag!
    let barrier = classify_mq_item(
        None,
        false,
        [MqTargetMeta {
            label: "//p:ignored_test",
            rule_class: "filegroup",
            is_test: false,
            is_manual: true,
            is_suite: false,
            is_mq_barrier: true,
            is_mq_always_verify: false,
            is_mq_ignore_affected: true,
            in_explicit_suite: false,
        }],
        &wildcards,
        &always,
        &ignored,
    );
    assert_eq!(barrier.mode, ImpactMode::Barrier);
    assert_eq!(barrier.barrier_class, BarrierClass::MqBarrierTag);
}

#[test]
fn a30_skr1_mq_batch_refuses_index_without_target_meta() {
    let tmp = TempDir::new().unwrap();
    let mut idx = Skr1Index {
        // Set FEAT_WORKSPACE_COMPLETE so this genuinely isolates missing FEAT_TARGET_META!
        feature_flags: FEAT_FILE_DEPS | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "abc1234567890".into(),
        flags_hash: "linux".into(),
        packages: vec!["p".into()],
        ..Default::default()
    };
    idx.rebuild_lookups();
    let cfg = MqImpactConfig {
        universe: vec!["//...".into()],
        ..Default::default()
    };
    let changes = vec![ImpactChange {
        id: "pr-1".into(),
        paths: vec!["p/a.rs".into()],
        file_changes: vec![],
    }];
    let err = idx
        .evaluate_mq_batch(tmp.path(), "abc1234567890", &cfg, &changes, Some("linux"))
        .unwrap_err();
    assert!(
        err.to_string().contains("FEAT_TARGET_META"),
        "A30: expected FEAT_TARGET_META error, got: {err}"
    );
}

// Note: Randomized Merkle/SCC & MQ classifier stress tests were collapsed into
// `tests/nemesis_model.rs` (with independent oracles, seed mutation, and shrinking).

// ===========================================================================
// 7. End-to-End Bazel Diff Fallback & Seed Parity Checks (A01, A05, A15)
// ===========================================================================

#[test]
fn a05_a15_discover_default_seeds_includes_all_root_globals_and_bazelrc_imports() {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    fs::write(ws.join("MODULE.bazel"), "").unwrap();
    fs::write(ws.join("REPO.bazel"), "").unwrap();
    fs::write(ws.join(".bazelversion"), "9.0.0\n").unwrap();
    fs::write(
        ws.join(".bazelrc"),
        "import %workspace%/tools/ci.bazelrc\ntry-import %workspace%/tools/ci.opts\ntry-import %workspace%/tools/missing.bazelrc\n",
    )
    .unwrap();
    fs::create_dir_all(ws.join("tools")).unwrap();
    fs::write(ws.join("tools/ci.bazelrc"), "build --copt=-O2\n").unwrap();
    fs::write(ws.join("tools/ci.opts"), "build --copt=-O3\n").unwrap();

    let seeds: BTreeSet<String> = discover_default_seeds(ws)
        .into_iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();
    assert!(seeds.contains("MODULE.bazel"));
    assert!(seeds.contains("REPO.bazel"));
    assert!(seeds.contains(".bazelversion"));
    assert!(seeds.contains(".bazelrc"));
    assert!(seeds.contains("tools/ci.bazelrc"));
    assert!(seeds.contains("tools/ci.opts"));
    // N23 / R3-1: Even an absent `try-import` path MUST remain a global seed so adding or
    // deleting it in a PR always triggers root-global invalidation (and changes seed digest).
    assert!(seeds.contains("tools/missing.bazelrc"));
}

#[test]
fn a01_deleted_globbed_source_without_base_snapshot_still_selects_consumer() {
    if Command::new("bazel").arg("--version").output().is_err() {
        return;
    }
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _guard = common::BazelShutdownGuard::new(ws);

    fs::write(ws.join("MODULE.bazel"), "module(name = \"a01_test\")\n").unwrap();
    fs::create_dir_all(ws.join("p")).unwrap();
    fs::write(
        ws.join("p/BUILD.bazel"),
        "filegroup(name = \"files\", srcs = glob([\"*.txt\"]))\n",
    )
    .unwrap();
    fs::write(ws.join("p/a.txt"), "a\n").unwrap();
    fs::write(ws.join("p/b.txt"), "b\n").unwrap();

    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(ws)
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "git {:?} failed: {}", args, String::from_utf8_lossy(&out.stderr));
    };
    git(&["init", "-b", "main"]);
    git(&["config", "commit.gpgsign", "false"]);
    git(&["config", "user.email", "t@t.com"]);
    git(&["config", "user.name", "t"]);
    git(&["add", "."]);
    git(&["commit", "-m", "base"]);

    // Delete `p/b.txt` (matches glob in `p/BUILD.bazel`, NO BUILD edit, NO base snapshot!).
    fs::remove_file(ws.join("p/b.txt")).unwrap();
    git(&["add", "-A"]);
    git(&["commit", "-m", "delete b.txt"]);

    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    let out = Command::new(bin)
        .args([
            "diff",
            "--base",
            "HEAD~1",
            "--head",
            "HEAD",
            "--workspacePath",
            ws.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "bazel-delta diff failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: BTreeSet<&str> = stdout.lines().collect();
    assert!(
        lines.contains("//p:files"),
        "A01: deleting globbed p/b.txt without base snapshot MUST still select //p:files, got {lines:?}"
    );
}

#[test]
fn a34_mq_impact_rejects_duplicate_item_ids_in_request() {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    fs::write(ws.join("MODULE.bazel"), "").unwrap();
    let req = ImpactRequest {
        schema_version: 1,
        base_sha: "abc".into(),
        changes: vec![
            ImpactChange {
                id: "dup".into(),
                paths: vec!["MODULE.bazel".into()],
                file_changes: vec![],
            },
            ImpactChange {
                id: "dup".into(),
                paths: vec![],
                file_changes: vec![],
            },
        ],
    };
    assert!(
        bazel_delta::mq_impact::run_mq_impact("bazel", ws, &MqImpactConfig::default(), &req).is_err(),
        "A34: duplicate item IDs in ImpactRequest must error instead of letting Scoped overwrite Barrier"
    );
}

fn next_u64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

// ===========================================================================
// 8. Round-2 Hardening Regressions (A09, A17b, A20b, aquery)
// (A07, A23b, A27b, R2-#2, R2-#8, and sc-rs iquote regressions were collapsed
//  into `tests/nemesis_model.rs`.)
// ===========================================================================

#[cfg(unix)]
#[test]
fn a09_symlink_to_dir_and_referent_exec_bit_invalidate_hash_file() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let tmp = TempDir::new().unwrap();
    let dir = tmp.path().join("real_dir");
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("child.txt"), "v1").unwrap();
    let link_dir = tmp.path().join("link_dir");
    symlink(&dir, &link_dir).unwrap();

    let h1 = hash_file(&link_dir).unwrap();
    fs::write(dir.join("child.txt"), "v2").unwrap();
    let h2 = hash_file(&link_dir).unwrap();
    assert_ne!(h1, h2, "A09: mutating file inside symlinked directory must change hash_file(symlink)");

    // Symlink to regular file: changing referent executable bit MUST change hash!
    let target_file = tmp.path().join("script.sh");
    fs::write(&target_file, "#!/bin/sh\necho hi\n").unwrap();
    fs::set_permissions(&target_file, fs::Permissions::from_mode(0o644)).unwrap();
    let link_file = tmp.path().join("link_script.sh");
    symlink(&target_file, &link_file).unwrap();

    let hf1 = hash_file(&link_file).unwrap();
    fs::set_permissions(&target_file, fs::Permissions::from_mode(0o755)).unwrap();
    let hf2 = hash_file(&link_file).unwrap();
    assert_ne!(hf1, hf2, "A09: changing symlink referent exec bit must change hash_file(symlink)");
}

#[test]
fn a17b_cquery_config_specific_edge_swap_changes_hash() {
    let make = |cfg1_dep: &str, cfg2_dep: &str| {
        let mut g = BuildGraph::with_capacity(6);
        let c1 = Configuration {
            id: Some(1),
            checksum: Some("cfg_linux".into()),
            ..Default::default()
        };
        let c2 = Configuration {
            id: Some(2),
            checksum: Some("cfg_exec".into()),
            ..Default::default()
        };
        let rule = |dep: &str| Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//p:app".into()),
                rule_class: Some("cc_binary".into()),
                configured_rule_input: vec![ConfiguredRuleInput {
                    label: Some(dep.into()),
                    ..Default::default()
                }],
                ..Default::default()
            }),
            ..Default::default()
        };
        g.ingest_configured_target(rule(cfg1_dep), Some(&c1), None, None);
        g.ingest_configured_target(rule(cfg2_dep), Some(&c2), None, None);
        g.build_reverse_edges();
        let hashes = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
        hashes.node_hashes[g.node_by_label("//p:app").unwrap().0 as usize]
    };

    let h_xy = make("//p:x", "//p:y");
    let h_yx = make("//p:y", "//p:x");
    assert_ne!(
        h_xy, h_yx,
        "A17b: swapping dependencies across two configurations must change target hash"
    );
}

#[test]
fn a20b_metadata_less_json_snapshot_rejects_metadata_filters() {
    let tmp = TempDir::new().unwrap();
    let snap = Snapshot {
        entries: vec![SnapshotEntry {
            label: "//p:t".into(),
            hash: [0x11; 32],
            kind: bazel_delta::graph::TargetKind::Rule,
            rule_class: "rust_test".into(),
            tags: vec![],
        }],
        has_metadata: true,
        provenance: None,
    };
    let p_json = tmp.path().join("s.json");
    snap.write_to_path(&p_json, SnapshotFormat::Json).unwrap();
    let loaded = Snapshot::read_from_path(&p_json).unwrap();
    assert!(!loaded.has_metadata);

    // Unfiltered diff over JSON snapshot succeeds.
    assert!(try_diff_snapshots(&loaded, &loaded, &DiffFilter::default()).is_ok());

    // Metadata-dependent filter (`rule_classes` or `exclude_tags`) MUST fail closed!
    let rc_filter = DiffFilter {
        rule_classes: vec!["rust_test".into()],
        ..Default::default()
    };
    assert_eq!(
        try_diff_snapshots(&loaded, &loaded, &rc_filter).unwrap_err(),
        TcbError::MissingSnapshotMetadata,
        "A20b: metadata-less JSON snapshot must reject --rule-class filtering"
    );
}

#[test]
fn tgr1_eval_raw_enforces_revision_auth_and_declared_overlay() {
    let mut aidx = InvertedActionIndex::default();
    aidx.index_sha = "".into();
    aidx.flags_fingerprint = "linux".into();
    let tgr_unauth = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&aidx, None));
    let pr = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/a.cc").unwrap(),
    }];
    assert!(matches!(
        tgr_unauth.eval_raw(&Tgr1EvalRequest {
            base_sha: "abc123",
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
        }),
        Skr1RawOutcome::Fallback(_)
    ));

    // Stale drift hitting a discovering action without declared overlay MUST fail closed!
    aidx.index_sha = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".into();
    aidx.includes_declared_inputs = false;
    aidx.artifact_paths.insert(1, "p/a.cc".into());
    aidx.path_to_artifacts.insert("p/a.cc".into(), vec![1]);
    aidx.artifact_to_depsets.insert(1, vec![1]);
    aidx.depset_to_actions.insert(1, vec![0]);
    aidx.actions.push(IndexedAction {
        target_label: "//p:cc".into(),
        mnemonic: "CppCompile".into(),
        action_key: "k0".into(),
        discovers_inputs: true,
        is_no_cache: false,
        primary_output_path: "bazel-out/p/a.o".into(),
        input_dep_set_ids: vec![1],
        declared_extra_dep_set_ids: vec![],
        output_artifact_ids: vec![],
    });
    let tgr_no_ov = Tgr1Index::from_skr1(&Skr1Index::from_action_index(&aidx, None));
    assert!(matches!(
        tgr_no_ov.eval_raw(&Tgr1EvalRequest {
            base_sha: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            pr_flags_hash: "linux",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&pr),
            pr_changes: &pr,
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
            base_sha_mq_mode: false,
        }),
        Skr1RawOutcome::Fallback(_)
    ));
}

// ===========================================================================
// 9. Round-2 Codex Astra Adversarial Break Regressions (R2-#1..R2-#22)
// ===========================================================================

#[test]
fn r2_03_04_13_skr1_header_crc_feature_flags_and_admission_guards() {
    let idx = Skr1Index {
        feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "abc1234567890".into(),
        flags_hash: "linux".into(),
        packages: vec!["p".into()],
        targets: vec![Skr1Target {
            label: "//p:t".into(),
            pkg_id: 0,
            rule_class: "rust_test".into(),
            flags: 0,
            tags: vec![],
        }],
        art_to_depsets: Csr::empty(0),
        depset_to_parents: Csr::empty(0),
        depset_to_actions: Csr::empty(0),
        declared_depset_to_actions: Csr::empty(0),
        action_outputs: Csr::empty(0),
        file_dep_pkgs: Csr::empty(0),
        file_dep_targets: Csr::empty(0),
        ..Default::default()
    };
    let mut raw = idx.to_bytes();
    Skr1Index::from_bytes(&raw).expect("valid SKR1 must decode");

    // R2-#3a: Flipping 1 bit in header `feature_flags` (bytes 8..12) MUST fail CRC!
    raw[8] ^= 0x01;
    assert!(
        Skr1Index::from_bytes(&raw).is_err(),
        "R2-#3: mutating SKR1 feature_flags must be caught by CRC32"
    );

    // R2-#3b: Trailing bytes appended after valid payload (even if CRC were recomputed) or unknown feature bit must fail!
    let mut bad_feat = idx.clone();
    bad_feat.feature_flags |= 1 << 30;
    assert!(
        Skr1Index::from_bytes(&bad_feat.to_bytes()).is_err(),
        "R2-#3: unknown SKR1 feature bits must be rejected"
    );

    // R2-#4: Scoped SKR1 (without FEAT_WORKSPACE_COMPLETE) refused for workspace-wide mq-impact!
    let mut scoped = idx.clone();
    scoped.feature_flags = FEAT_FILE_DEPS | FEAT_TARGET_META;
    scoped.rebuild_lookups();
    let tmp = TempDir::new().unwrap();
    let cfg = MqImpactConfig::default();
    assert!(
        scoped
            .evaluate_mq_batch(tmp.path(), "abc1234567890", &cfg, &[], Some("linux"))
            .is_err(),
        "R2-#4: scoped SKR1 without FEAT_WORKSPACE_COMPLETE must fail closed for //..."
    );

    // R2-#13: Metadata-less SKR1 refused by `evaluate_diff`!
    let mut no_meta = idx.clone();
    no_meta.feature_flags = FEAT_FILE_DEPS | FEAT_WORKSPACE_COMPLETE;
    no_meta.rebuild_lookups();
    let diff = no_meta.evaluate_diff(
        "abc1234567890",
        "linux",
        &[],
        &[],
        &[],
        &Skr1EvalOptions::default(),
    );
    assert!(
        matches!(diff, Skr1EvalOutcome::Fallback(_)),
        "R2-#13: evaluate_diff must fall back when FEAT_TARGET_META is absent"
    );
}

#[test]
fn r2_05_06_aquery_conflicting_pruned_flag_and_patch_overlay_downgrade() {
    let tmp = TempDir::new().unwrap();
    // R2-#5: Explicit `--noinclude_pruned_inputs` when `include_pruned_inputs = true` MUST error before spawning Bazel!
    let err = query_action_index(
        "/nonexistent/bazel",
        tmp.path(),
        "//...",
        true,
        &["--noinclude_pruned_inputs".to_string()],
        "abc123",
        "linux",
    )
    .unwrap_err();
    assert!(
        err.to_string().contains("noinclude_pruned_inputs"),
        "R2-#5: expected conflict error, got: {err}"
    );
}

#[test]
fn r2_07_cquery_configured_child_configuration_swap_changes_parent_hash() {
    // R2-#7: Same child label `//p:lib` under two different `configuration_id`s (`cfg_a` vs `cfg_b`).
    let make = |child_cfg_id: u32| {
        let mut g = BuildGraph::with_capacity(6);
        let c_parent = Configuration { id: Some(1), checksum: Some("cfg_parent".into()), ..Default::default() };
        let mut cfg_by_id = rustc_hash::FxHashMap::default();
        cfg_by_id.insert(1u32, c_parent.clone());
        cfg_by_id.insert(
            2u32,
            Configuration { id: Some(2), checksum: Some("cfg_lib_a".into()), ..Default::default() },
        );
        cfg_by_id.insert(
            3u32,
            Configuration { id: Some(3), checksum: Some("cfg_lib_b".into()), ..Default::default() },
        );
        let app = Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some("//p:app".into()),
                rule_class: Some("cc_binary".into()),
                configured_rule_input: vec![ConfiguredRuleInput {
                    label: Some("//p:lib".into()),
                    configuration_id: Some(child_cfg_id),
                    ..Default::default()
                }],
                ..Default::default()
            }),
            ..Default::default()
        };
        g.ingest_configured_target_with_configs(app, Some(&c_parent), None, Some(&cfg_by_id), None);
        g.build_reverse_edges();
        let hashes = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
        hashes.node_hashes[g.node_by_label("//p:app").unwrap().0 as usize]
    };

    assert_ne!(
        make(2),
        make(3),
        "R2-#7: changing child ConfiguredRuleInput configuration_id on same label must change parent hash"
    );
}

#[cfg(unix)]
#[test]
fn r2_09_symlink_referent_seeds_query_graph_and_skr1_alias() {
    use std::os::unix::fs::symlink;
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    fs::create_dir_all(ws.join("p")).unwrap();
    fs::create_dir_all(ws.join("data")).unwrap();
    fs::write(ws.join("data/value.txt"), "v1\n").unwrap();
    symlink("../data/value.txt", ws.join("p/input.txt")).unwrap();

    // BuildGraph resolves `p/input.txt` -> referent `data/value.txt`!
    let mut g = BuildGraph::with_capacity(4);
    let rule = Target {
        r#type: Some(target_type::RULE),
        rule: Some(Rule {
            name: Some("//p:gate".into()),
            rule_class: Some("sh_test".into()),
            rule_input: vec!["//p:input.txt".into()],
            ..Default::default()
        }),
        ..Default::default()
    };
    g.ingest_target(rule, Some(ws));
    g.resolve_source_stubs_and_symlinks(Some(ws));
    g.build_reverse_edges();

    let seeds = g.source_nodes_for_path("data/value.txt");
    assert!(!seeds.is_empty(), "R2-#9: referent path data/value.txt must resolve to source node");
    let impacted = g.reverse_deps(&seeds);
    let labels: Vec<&str> = impacted.iter().map(|&id| g.label_of(id)).collect();
    assert!(
        labels.contains(&"//p:gate"),
        "R2-#9: editing symlink referent data/value.txt must reach //p:gate; got {labels:?}"
    );

    // SKR1 constructed from action index + query_graph must ALSO wire referent alias!
    let mut aidx = InvertedActionIndex::default();
    aidx.index_sha = "abc1234567890".into();
    aidx.flags_fingerprint = "linux".into();
    aidx.artifact_paths.insert(1, "p/input.txt".into());
    aidx.path_to_artifacts.insert("p/input.txt".into(), vec![1]);
    aidx.artifact_to_depsets.insert(1, vec![1]);
    aidx.depset_to_actions.insert(1, vec![0]);
    aidx.actions.push(bazel_delta::aquery::IndexedAction {
        target_label: "//p:gate".into(),
        mnemonic: "TestRunner".into(),
        action_key: "k0".into(),
        discovers_inputs: false,
        is_no_cache: false,
        primary_output_path: "bazel-out/p/gate.out".into(),
        input_dep_set_ids: vec![1],
        declared_extra_dep_set_ids: vec![],
        output_artifact_ids: vec![],
    });

    let mut skr1 = Skr1Index::from_action_index(&aidx, Some(&g));
    skr1.feature_flags |= FEAT_WORKSPACE_COMPLETE;
    let diff = skr1.evaluate_diff(
        "abc1234567890",
        "linux",
        &[],
        &[FileChange { kind: FileChangeKind::Modified, path: "data/value.txt".into() }],
        &[],
        &Skr1EvalOptions::default(),
    );
    assert!(
        diff.patterns().unwrap().contains(&"//p:gate".to_string()),
        "R2-#9: SKR1 must alias symlink referent data/value.txt -> //p:gate"
    );
}

#[test]
fn r2_10_14_15_16_17_22_strict_status_wildcards_json_kind_csr_and_lock_enum() {
    // R2-#10: Multi-char status `"MALFORMED"` must be rejected!
    let res = validate_mq_item_paths(&[], &[("MALFORMED".to_string(), "p/a.rs".to_string())]);
    assert!(
        res.is_err(),
        "R2-#10: validate_mq_item_paths must reject multi-byte status strings like MALFORMED"
    );

    // R2-#14 & R2-#15 & R2-#22: `needs_exact_patterns` blocks wildcards AND built-in root globals;
    // contradictory `MODULE.bazel.lock` in pr_changes with `LockChange::Unchanged` falls back!
    let mut idx = Skr1Index {
        feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "abc1234567890".into(),
        flags_hash: "linux".into(),
        packages: vec!["p".into()],
        targets: vec![Skr1Target {
            label: "//p:slow".into(),
            pkg_id: 0,
            rule_class: "sh_test".into(),
            flags: 0,
            tags: vec!["slow".into()],
        }],
        file_dep_paths: vec!["p/BUILD.bazel".into()],
        file_dep_pkgs: Csr::from_adj(&[vec![0]]),
        file_dep_targets: Csr::from_adj(&[vec![0]]),
        ..Default::default()
    };
    idx.rebuild_lookups();

    let tgr1 = Tgr1Index::from_skr1(&idx);
    let build_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/BUILD.bazel").unwrap(),
    }];
    let req_ex = Tgr1EvalRequest {
        base_sha: "abc1234567890",
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &build_edit,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: true,
        base_sha_mq_mode: false,
    };
    assert!(
        matches!(tgr1.eval_raw(&req_ex), Skr1RawOutcome::Fallback(_)),
        "R2-#14: wildcards with needs_exact_patterns (custom --exclude-tag / --include-manual) must Fallback"
    );

    let rc_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse(".bazelrc").unwrap(),
    }];
    let req_rc = Tgr1EvalRequest { pr_changes: &rc_edit, ..req_ex };
    assert!(
        matches!(tgr1.eval_raw(&req_rc), Skr1RawOutcome::Fallback(_)),
        "R2-#15: root-global edit with needs_exact_patterns must Fallback to Bazel"
    );

    let lock_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("MODULE.bazel.lock").unwrap(),
    }];
    let req_contradict = Tgr1EvalRequest {
        pr_changes: &lock_edit,
        lock: &LockChange::Unchanged,
        needs_exact_patterns: false,
        ..req_ex
    };
    assert!(
        matches!(tgr1.eval_raw(&req_contradict), Skr1RawOutcome::Fallback(_)),
        "R2-#22: MODULE.bazel.lock in pr_changes with LockChange::Unchanged must Fallback"
    );

    // R2-#16: Metadata-less JSON snapshot rejects `target_kinds` filter!
    let tmp = TempDir::new().unwrap();
    let snap = Snapshot {
        entries: vec![SnapshotEntry {
            label: "//p:input.cc".into(),
            hash: [0x33; 32],
            kind: TargetKind::SourceFile,
            rule_class: String::new(),
            tags: vec![],
        }],
        has_metadata: true,
        provenance: None,
    };
    let p_json = tmp.path().join("all.json");
    snap.write_to_path(&p_json, SnapshotFormat::Json).unwrap();
    let loaded = Snapshot::read_from_path(&p_json).unwrap();
    let kind_filter = DiffFilter {
        target_kinds: vec![TargetKind::SourceFile],
        ..Default::default()
    };
    assert_eq!(
        try_diff_snapshots(&loaded, &loaded, &kind_filter).unwrap_err(),
        TcbError::MissingSnapshotMetadata,
        "R2-#16: metadata-less JSON snapshot must reject target_kinds filtering"
    );

    // R2-#17: `reverse_bfs_graph` rejects malformed CSR offsets & out-of-range edge targets!
    assert!(
        matches!(
            reverse_bfs_graph(&[0, 2, 2], &[1], 2, &[0]),
            Err(TcbError::InvalidCsr { .. })
        ),
        "R2-#17: truncated CSR edges must return Err(InvalidCsr)"
    );
    assert!(
        matches!(
            reverse_bfs_graph(&[0, 1, 1], &[99], 2, &[0]),
            Err(TcbError::InvalidCsr { .. })
        ),
        "R2-#17: out-of-bounds CSR edge target must return Err(InvalidCsr)"
    );
}

#[test]
fn r2_01_11_real_bazel_subpackage_boundary_and_mq_schema_version_e2e() {
    let bin = env!("CARGO_BIN_EXE_bazel-delta");

    // R2-#11: `mq-impact` CLI must reject unsupported `schema_version` immediately!
    let bad_req = serde_json::json!({
        "schema_version": 2,
        "base_sha": "abc123",
        "changes": []
    });
    let mut child = Command::new(bin)
        .args(["mq-impact", "--bazelPath", "/nonexistent/bazel"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(bad_req.to_string().as_bytes())
            .unwrap();
    }
    let out = child.wait_with_output().unwrap();
    assert!(
        !out.status.success(),
        "R2-#11: mq-impact CLI must reject schema_version != 1"
    );

    // R2-#1: Real Bazel 9 E2E — adding `p/sub/BUILD.bazel` inside parent `p` with `glob(["**/*.txt"])`
    // MUST impact `//p:sources` in `bazel-delta diff` without a base snapshot!
    if Command::new("bazel").arg("--version").output().is_err() {
        eprintln!("skipping R2-#1 real Bazel subpackage boundary test: bazel not found");
        return;
    }
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);
    fs::write(ws.join("MODULE.bazel"), "module(name = \"r2_subpkg\", version = \"0.1.0\")\n").unwrap();
    fs::create_dir_all(ws.join("p/sub")).unwrap();
    fs::write(
        ws.join("p/BUILD.bazel"),
        "filegroup(name = \"sources\", srcs = glob([\"**/*.txt\"]))\n",
    )
    .unwrap();
    fs::write(ws.join("p/keep.txt"), "keep\n").unwrap();
    fs::write(ws.join("p/sub/data.txt"), "hello\n").unwrap();

    let git = |args: &[&str]| {
        let s = Command::new("git")
            .current_dir(ws)
            .args(args)
            .output()
            .expect("git");
        assert!(s.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&s.stderr));
    };
    git(&["init", "-q"]);
    git(&["config", "commit.gpgsign", "false"]);
    git(&["config", "user.email", "tcb@example.com"]);
    git(&["config", "user.name", "TCB"]);
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "base"]);

    // Add subpackage BUILD file (now `p/sub/data.txt` leaves `//p:sources`'s glob!).
    fs::write(ws.join("p/sub/BUILD.bazel"), "# new subpackage\n").unwrap();
    git(&["add", "p/sub/BUILD.bazel"]);
    git(&["commit", "-q", "-m", "add subpackage"]);

    let diff_out = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--base",
            "HEAD~1",
            "--head",
            "HEAD",
        ])
        .output()
        .unwrap();
    assert!(
        diff_out.status.success(),
        "R2-#1 diff failed: {}",
        String::from_utf8_lossy(&diff_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&diff_out.stdout);
    let targets: Vec<&str> = stdout.lines().collect();
    assert!(
        targets.contains(&"//p:sources"),
        "R2-#1: adding p/sub/BUILD.bazel must seed parent //p:sources! Got: {targets:?}"
    );
}

/// Real-Bazel + Real-Git Boundary Witness (Codex Astra Counterexample #14):
/// Stale drift modifying a symlinked `.bzl` referent (`p/defs.bzl -> ../shared/rules.star`,
/// where the referent does NOT end in `.bzl`) changes graph structure without looking like a
/// `.bzl` filename edit. TGR1 MUST recognize the indexed `file_dep_paths` referent during stale
/// drift and fail closed to Bazel so a subsequent PR editing a newly wired source is never missed!
#[cfg(unix)]
#[test]
fn real_bazel_stale_drift_symlinked_bzl_referent_fails_closed() {
    if Command::new("bazel").arg("--version").output().is_err() {
        if std::env::var("BAZEL_DELTA_REQUIRE_BAZEL").ok().as_deref() == Some("1") {
            panic!("BAZEL_DELTA_REQUIRE_BAZEL=1 set but bazel not found");
        }
        return;
    }
    let bin = env!("CARGO_BIN_EXE_bazel-delta");
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    let _bazel_guard = common::BazelShutdownGuard::new(ws);

    fs::write(ws.join("MODULE.bazel"), "module(name = \"sym_bzl_drift\", version = \"0.1.0\")\n").unwrap();
    fs::create_dir_all(ws.join("shared")).unwrap();
    fs::create_dir_all(ws.join("p")).unwrap();
    fs::write(
        ws.join("shared/rules.star"),
        "def my_app(name):\n    native.genrule(name = name, srcs = [\"old.txt\"], outs = [name + \".out\"], cmd = \"cp $< $@\")\n",
    )
    .unwrap();
    std::os::unix::fs::symlink("../shared/rules.star", ws.join("p/defs.bzl")).unwrap();
    fs::write(ws.join("p/BUILD.bazel"), "load(\"//p:defs.bzl\", \"my_app\")\nmy_app(name = \"app\")\n").unwrap();
    fs::write(ws.join("p/old.txt"), "old_v1\n").unwrap();
    fs::write(ws.join("p/new.txt"), "new_v1\n").unwrap();

    let git = |args: &[&str]| -> String {
        let out = Command::new("git").current_dir(ws).args(args).output().expect("git");
        assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    git(&["init", "-q"]);
    git(&["config", "commit.gpgsign", "false"]);
    git(&["config", "user.email", "tcb@example.com"]);
    git(&["config", "user.name", "TCB"]);
    // Settle MODULE.bazel.lock before baseline commit so workspace is clean.
    let settle = Command::new("bazel").current_dir(ws).args(["aquery", "//..."]).output().unwrap();
    assert!(settle.status.success(), "bazel settle failed: {}", String::from_utf8_lossy(&settle.stderr));
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "M0 baseline"]);

    let idx_dir = TempDir::new().unwrap();
    let idx_path = idx_dir.path().join("m0.tgr1");
    let idx_out = Command::new(bin)
        .args(["index-skr1", "--workspacePath", ws.to_str().unwrap(), "--output", idx_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(idx_out.status.success(), "index-skr1 failed: {}", String::from_utf8_lossy(&idx_out.stderr));

    // M1 (drift): edit symlink referent `shared/rules.star` so `//p:app` now depends on `p/new.txt`.
    fs::write(
        ws.join("shared/rules.star"),
        "def my_app(name):\n    native.genrule(name = name, srcs = [\"new.txt\"], outs = [name + \".out\"], cmd = \"cp $< $@\")\n",
    )
    .unwrap();
    git(&["add", "shared/rules.star"]);
    git(&["commit", "-q", "-m", "M1 drift symlinked bzl referent"]);
    let sha_m1 = git(&["rev-parse", "HEAD"]);

    // M2 (PR on top of M1): modify `p/new.txt` (which was unused at M0!).
    fs::write(ws.join("p/new.txt"), "new_v2\n").unwrap();
    git(&["add", "p/new.txt"]);
    git(&["commit", "-q", "-m", "M2 pr edit new.txt"]);
    let sha_m2 = git(&["rev-parse", "HEAD"]);

    let diff_out = Command::new(bin)
        .args([
            "diff",
            "--workspacePath",
            ws.to_str().unwrap(),
            "--base",
            &sha_m1,
            "--head",
            &sha_m2,
            "--skr1",
            idx_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(diff_out.status.success(), "diff failed: {}", String::from_utf8_lossy(&diff_out.stderr));
    let j: serde_json::Value = serde_json::from_slice(&diff_out.stdout).unwrap();
    let impacted: Vec<&str> = j["impacted_targets"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(
        !j.get("skr1_fast_path").and_then(|v| v.as_bool()).unwrap_or(false),
        "Codex #14: stale drift on symlinked .bzl referent `shared/rules.star` MUST fail closed to Bazel! Got: {j}"
    );
    assert!(
        impacted.contains(&"//p:app"),
        "Codex #14: //p:app MUST be impacted when drift rewired it to p/new.txt! Got: {j}"
    );
}

/// Mechanical architecture verifier (Compress -> Break -> Lock):
/// 1. Zero circular dependencies across all `src/*.rs` production modules.
/// 2. True transitive TCB closure (`wire`, `glob`, `label`, `merkle`, `tcb`, `tgr1`):
///    every module reachable via `crate::*` from any TCB file MUST stay inside the TCB set,
///    enforce `#![forbid(unsafe_code)]`, contain zero I/O, and satisfy `<= 110` chars/line.
/// 3. Non-kernel file-size ceiling (`<= 1,500` total lines per `/code-taste`).
#[test]
fn architecture_acyclic_dag_and_transitive_tcb_perimeter_lock() {
    use std::collections::{BTreeMap, BTreeSet};

    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let src_dir = manifest.join("src");
    let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut line_counts: BTreeMap<String, usize> = BTreeMap::new();

    for entry in fs::read_dir(&src_dir).expect("read src/") {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let stem = path.file_stem().unwrap().to_str().unwrap().to_string();
        if stem == "lib" {
            continue;
        }
        let content = fs::read_to_string(&path).unwrap();
        line_counts.insert(stem.clone(), content.lines().count());
        let prod = content.split("#[cfg(test)]").next().unwrap_or(&content);
        let mut mod_deps = BTreeSet::new();
        for prefix in ["crate::", "bazel_delta::"] {
            let mut rest = prod;
            while let Some(idx) = rest.find(prefix) {
                rest = &rest[idx + prefix.len()..];
                let ident: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !ident.is_empty() && ident != stem && src_dir.join(format!("{ident}.rs")).exists() {
                    mod_deps.insert(ident);
                }
            }
        }
        deps.insert(stem, mod_deps);
    }

    // 1. Acyclicity check across all `src/*.rs` modules (3-color DFS).
    let mut color: BTreeMap<String, u8> = BTreeMap::new();
    let mut stack: Vec<String> = Vec::new();
    fn dfs_cycle(
        u: &str,
        deps: &BTreeMap<String, BTreeSet<String>>,
        color: &mut BTreeMap<String, u8>,
        stack: &mut Vec<String>,
        cycles: &mut Vec<String>,
    ) {
        color.insert(u.to_string(), 1);
        stack.push(u.to_string());
        if let Some(nbrs) = deps.get(u) {
            for v in nbrs {
                match color.get(v).copied().unwrap_or(0) {
                    1 => {
                        let pos = stack.iter().position(|x| x == v).unwrap_or(0);
                        let mut cyc = stack[pos..].to_vec();
                        cyc.push(v.clone());
                        cycles.push(cyc.join(" -> "));
                    }
                    0 => dfs_cycle(v, deps, color, stack, cycles),
                    _ => {}
                }
            }
        }
        stack.pop();
        color.insert(u.to_string(), 2);
    }
    let mut cycles = Vec::new();
    for node in deps.keys() {
        if color.get(node).copied().unwrap_or(0) == 0 {
            dfs_cycle(node, &deps, &mut color, &mut stack, &mut cycles);
        }
    }
    assert!(
        cycles.is_empty(),
        "Architecture lock failed — circular dependencies in src/: {cycles:?}"
    );

    // 2. Closed transitive TCB perimeter check.
    let tcb_set: BTreeSet<&str> = ["wire", "glob", "label", "merkle", "tcb", "tgr1"]
        .into_iter()
        .collect();
    let forbidden_io = [
        "std::fs",
        "std::process",
        "std::env",
        "std::net",
        "Command::new",
    ];
    for &m in &tcb_set {
        let p = src_dir.join(format!("{m}.rs"));
        if !p.exists() {
            panic!("TCB module src/{m}.rs missing");
        }
        if let Some(nbrs) = deps.get(m) {
            for dep in nbrs {
                assert!(
                    tcb_set.contains(dep.as_str()),
                    "Transitive TCB leak: src/{m}.rs imports non-TCB module `crate::{dep}`"
                );
            }
        }
        let text = fs::read_to_string(&p).unwrap();
        let prod = text.split("#[cfg(test)]").next().unwrap_or(&text);
        assert!(
            text.contains("#![forbid(unsafe_code)]"),
            "TCB module src/{m}.rs must declare #![forbid(unsafe_code)]"
        );
        for pat in forbidden_io {
            assert!(
                !prod.contains(pat),
                "TCB module src/{m}.rs must contain zero I/O (found `{pat}`)"
            );
        }
        for (idx, line) in prod.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "TCB module src/{m}.rs:{} exceeds 110 chars ({})",
                idx + 1,
                line.chars().count()
            );
        }
    }

    // 3. Non-kernel file-size ceiling (<= 1,500 lines per /code-taste).
    let hot_kernels: BTreeSet<&str> = ["graph", "merkle", "proto", "hasher", "tgr1", "snapshot", "cache"]
        .into_iter()
        .collect();
    for (stem, &lines) in &line_counts {
        if !hot_kernels.contains(stem.as_str()) {
            assert!(
                lines <= 1500,
                "Non-kernel mixed-file leak: src/{stem}.rs has {lines} lines (cap: 1500)"
            );
        }
    }
}

/// Strips `#[cfg(test)]` tail, line comments, and quoted string literals from a Rust source file
/// so static bug-class detectors test only production code (never comments, strings, or tests).
fn strip_prod_comments_and_strings(src: &str) -> String {
    let prod = src.split("#[cfg(test)]").next().unwrap_or(src);
    let mut out = String::with_capacity(prod.len());
    for line in prod.lines() {
        let mut chars = line.chars().peekable();
        let mut in_str = false;
        while let Some(c) = chars.next() {
            if in_str {
                if c == '\\' {
                    let _ = chars.next();
                } else if c == '"' {
                    in_str = false;
                    out.push('"');
                }
                continue;
            }
            if c == '/' && chars.peek() == Some(&'/') {
                break;
            }
            if c == '"' {
                in_str = true;
                out.push('"');
                continue;
            }
            out.push(c);
        }
        out.push('\n');
    }
    out
}

/// Permanent hard-`0` bug-class bans across `src/*.rs` production code (with positive + negative
/// fixtures verifying detector hygiene on clean code, tests, comments, and string literals):
/// - `0` production `.unwrap()` calls (use `Result` + `?`)
/// - `0` `unsafe` code
/// - `0` raw `fs::write` outside `src/fs_atomic.rs` (no torn writes)
/// - `0` `File::create` anywhere in `src/` (`fs_atomic.rs` uses `OpenOptions::create_new(true)`)
/// - `0` backslash rewriting outside `src/label.rs` (stored keys and lookups must share one spelling)
/// - `0` lossy path text in `src/hasher.rs` (two paths must not share one digest)
/// - `0` piped-stderr children outside `src/bazel.rs` (its driver keeps the exit status and stderr)
/// - `0` zstd writers outside the modules that enforce their reader's size limit
/// - `0` `Command::new("git")` outside `src/git.rs` (`--no-replace-objects` enforced centrally)
#[test]
fn production_hard_zero_bug_class_bans_lock() {
    let scan_violations = |stem: &str, src: &str| -> Vec<String> {
        let code = strip_prod_comments_and_strings(src);
        let prod_raw = src.split("#[cfg(test)]").next().unwrap_or(src);
        let mut hits = Vec::new();
        for (i, line) in code.lines().enumerate() {
            if line.contains(".unwrap()") {
                hits.push(format!("src/{stem}.rs:{}: forbidden .unwrap()", i + 1));
            }
            if line.contains("unsafe ") || line.contains("unsafe{") {
                hits.push(format!("src/{stem}.rs:{}: forbidden unsafe", i + 1));
            }
            if line.contains("File::create(") {
                hits.push(format!(
                    "src/{stem}.rs:{}: forbidden File::create (use fs_atomic OpenOptions::create_new)",
                    i + 1
                ));
            }
            let owned: [(&str, bool, &str); 5] = [
                ("('\\\\', ", stem != "label", "backslash rewrite outside label::posix_path"),
                ("to_string_lossy(", stem == "hasher", "lossy path text in a digest"),
                ("read_to_string(", true, "UTF-8-only read of a file Bazel reads as bytes"),
                (".stderr(Stdio::piped())", stem != "bazel", "child outside bazel::run_streaming"),
                (
                    "zstd::Encoder::new(",
                    !["fs_atomic", "snapshot", "cache"].contains(&stem),
                    "zstd writer without a reader limit",
                ),
            ];
            for (pat, banned, why) in owned {
                if banned && line.contains(pat) {
                    hits.push(format!("src/{stem}.rs:{}: {why}", i + 1));
                }
            }
            if stem != "fs_atomic" && line.contains("fs::write(") {
                hits.push(format!(
                    "src/{stem}.rs:{}: raw non-atomic write outside fs_atomic.rs",
                    i + 1
                ));
            }
        }
        if stem != "git" {
            for (i, raw_line) in prod_raw.lines().enumerate() {
                let before_comment = raw_line.split("//").next().unwrap_or(raw_line);
                if before_comment.contains("Command::new(\"git\")") {
                    hits.push(format!(
                        "src/{stem}.rs:{}: raw Command::new(\"git\") outside git.rs",
                        i + 1
                    ));
                }
            }
        }
        hits
    };

    // 1. Positive fixtures (detector MUST fire on every banned pattern in production code).
    assert!(!scan_violations("demo", "fn f() { let _ = Some(1).unwrap(); }\n").is_empty());
    assert!(!scan_violations("demo", "fn f() { unsafe { } }\n").is_empty());
    assert!(!scan_violations("demo", "fn f() { let _ = fs::write(\"a\", b\"x\"); }\n").is_empty());
    assert!(!scan_violations("demo", "fn f() { let _ = File::create(\"a\"); }\n").is_empty());
    assert!(!scan_violations("demo", "fn f() { let _ = Command::new(\"git\"); }\n").is_empty());
    assert!(!scan_violations("demo", "fn f() { let _ = fs::read_to_string(\"a\"); }\n").is_empty());

    for (stem, owner, src) in [
        ("demo", "label", "fn f(p: &str) { p.replace('\\\\', \"/\"); }\n"),
        ("hasher", "demo", "fn f(p: &Path) { p.to_string_lossy(); }\n"),
        ("demo", "bazel", "fn f(c: &mut Command) { c.stderr(Stdio::piped()); }\n"),
        ("demo", "snapshot", "fn f(w: W) { zstd::Encoder::new(w, 3); }\n"),
    ] {
        assert_eq!(scan_violations(stem, src).len(), 1, "{src}");
        assert!(scan_violations(owner, src).is_empty(), "{src}");
        assert!(scan_violations(stem, &format!("// {src}")).is_empty(), "{src}");
    }

    // 2. Negative fixtures (detector MUST ignore comments, strings, #[cfg(test)], and owners).
    let clean_fixture = r#"
// Comment mentioning .unwrap(), unsafe { }, fs::write("a", b), File::create("a"), Command::new("git")
fn safe() -> &'static str {
    "literal .unwrap() fs::write( File::create("
}
#[cfg(test)]
mod tests {
    #[test]
    fn ok_in_tests() {
        let _ = Some(1).unwrap();
        let _ = std::fs::write("x", b"y");
    }
}
"#;
    assert!(scan_violations("demo", clean_fixture).is_empty());
    assert!(!scan_violations("fs_atomic", "fn f() { let _ = File::create(\"a\"); }\n").is_empty());
    assert!(scan_violations("git", "fn f() { let _ = Command::new(\"git\"); }\n").is_empty());

    // 3. Enforce hard `0` across every real production module in `src/*.rs`.
    let mut all_hits = Vec::new();
    for entry in fs::read_dir("src").expect("read src/") {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let stem = path.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&path).unwrap();
        all_hits.extend(scan_violations(stem, &src));
    }
    assert!(
        all_hits.is_empty(),
        "Hard-0 production bug-class bans violated:\n{}",
        all_hits.join("\n")
    );
}

/// Deterministic Git spawn-budget & differential parity lock for batched `rev-parse` and
/// `cat-file --batch-check` object resolution (non-flaky counter + stdin-injection + tag parity).
#[test]
fn git_batch_resolution_parity_and_spawn_budget_lock() {
    use bazel_delta::git::{
        GitObjectKind, git_spawn_count, probe_git_worktree, reset_git_spawn_count,
        resolve_git_object, resolve_git_objects_batch,
    };
    use bazel_delta::policy::{
        BaselineMatch, observe_git_revision_state_with_probe, resolve_baseline_match_against,
    };

    let tmp = TempDir::new().unwrap();
    let repo = tmp.path();
    let git = |args: &[&str]| -> String {
        let o = Command::new("git")
            .args(["-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"])
            .args(args)
            .current_dir(repo)
            .output()
            .expect("git");
        assert!(o.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&o.stderr));
        String::from_utf8_lossy(&o.stdout).trim().to_string()
    };
    git(&["init", "-b", "main"]);
    git(&["config", "commit.gpgsign", "false"]);
    git(&["config", "user.email", "t@e.com"]);
    git(&["config", "user.name", "T"]);
    fs::write(repo.join("a.txt"), "hello\n").unwrap();
    git(&["add", "."]);
    git(&["commit", "-m", "c1"]);
    let c1 = git(&["rev-parse", "HEAD"]);
    let t1 = git(&["rev-parse", "HEAD^{tree}"]);
    let b1 = git(&["rev-parse", "HEAD:a.txt"]);
    git(&["tag", "-a", "v1", "-m", "annotated tag"]);

    // 1. Differential parity: batched resolution matches single-object resolution across commit,
    //    tree, annotated tag, blob (rejected), nonexistent 40-hex (rejected), and stdin injection.
    let queries = [
        Some(c1.as_str()),
        Some(t1.as_str()),
        Some("v1"),
        Some(b1.as_str()),
        Some("1111111111111111111111111111111111111111"),
        Some("HEAD\nHEAD^{object}"),
        Some("--all"),
    ];
    let batch = resolve_git_objects_batch(repo, &queries);
    for (q, b_res) in queries.iter().zip(batch.iter()) {
        let single = q.and_then(|s| resolve_git_object(repo, s));
        assert_eq!(b_res, &single, "batch vs single mismatch for {q:?}");
    }
    assert_eq!(batch[0].as_ref().unwrap().kind, GitObjectKind::Commit);
    assert_eq!(batch[1].as_ref().unwrap().kind, GitObjectKind::Tree);
    assert_eq!(batch[2].as_ref().unwrap().oid, c1);
    assert_eq!(batch[3], None, "blob must be rejected");
    assert_eq!(batch[4], None, "nonexistent 40-hex must be rejected");
    assert_eq!(batch[5], None, "newline stdin injection must be rejected");
    assert_eq!(batch[6], None, "leading-dash option must be rejected");

    // 2. Deterministic spawn-count budgets (run sequentially on this thread):
    //    - `probe_git_worktree` + `observe_git_revision_state_with_probe` = 5 spawns total
    //      (1 rev-parse + 1 cat-file batch + 1 config + 1 ls-files + 1 status).
    //    - `resolve_baseline_match_against` on exact commit AND exact tree = 0 extra spawns!
    reset_git_spawn_count();
    let probe = probe_git_worktree(repo);
    let spawns_after_probe = git_spawn_count();
    assert_eq!(spawns_after_probe, 1, "probe_git_worktree must use 1 git spawn");

    let (rev, base_obj, _) =
        observe_git_revision_state_with_probe(repo, &probe, Some(&c1), None);
    assert!(rev.workspace_clean && rev.base_matches_checkout);
    let spawns_after_observe = git_spawn_count();
    assert_eq!(
        spawns_after_observe, 5,
        "probe + observe_git_revision_state_with_probe must use exactly 5 git spawns"
    );

    let base_obj = base_obj.unwrap();
    assert_eq!(
        resolve_baseline_match_against(repo, &c1, &base_obj),
        BaselineMatch::Exact { eval_base_sha: c1.clone() }
    );
    assert_eq!(
        resolve_baseline_match_against(repo, &t1, &base_obj),
        BaselineMatch::Exact { eval_base_sha: t1.clone() }
    );
    assert_eq!(
        git_spawn_count(),
        spawns_after_observe,
        "exact commit/tree match against VerifiedGitObject must use 0 extra git spawns"
    );
}

/// Direct mutation-hardening matrix covering every TCB & Merkle boundary predicate so
/// `cargo mutants` kills inverted/bypassed checks across `src/tcb.rs` and `src/merkle.rs`.
#[test]
fn tcb_and_merkle_mutation_boundary_matrix() {
    use bazel_delta::tcb::{
        BarrierClass, ImpactMode, MqTargetMeta, TargetFilter, build_external_pushdown_regex,
        classify_mq_item, csr_neighbors, diff_sorted_entries, ext_repo_matches, hash_merkle_node,
        is_build_file, is_buildable_rule_class, is_bzl_file, is_test_rule_class, precheck_mq_path,
        target_matches_filter, validate_mq_item_paths,
    };

    // 1. Merkle content-digest domain separation & >8-dep heap buffer + dep order invariance.
    let seed = [1u8; 32];
    let glob = [2u8; 32];
    let intr = [3u8; 32];
    let d1 = [4u8; 32];
    let d2 = [5u8; 32];
    let h_none = hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::None, &[]);
    let h_src1 =
        hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::SourceFile(d1), &[]);
    let h_src2 =
        hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::SourceFile(d2), &[]);
    let h_ext1 =
        hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::ExternalRepo(d1), &[]);
    assert_ne!(h_none, h_src1);
    assert_ne!(h_src1, h_src2);
    assert_ne!(h_src1, h_ext1);
    assert_ne!(h_none, h_ext1);

    let deps_fwd = [[10u8; 32], [20u8; 32]];
    let deps_rev = [[20u8; 32], [10u8; 32]];
    assert_eq!(
        hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::None, &deps_fwd),
        hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::None, &deps_rev)
    );
    let many_deps_fwd: Vec<[u8; 32]> = (0u8..9).map(|i| [i; 32]).collect();
    let many_deps_rev: Vec<[u8; 32]> = (0u8..9).rev().map(|i| [i; 32]).collect();
    assert_eq!(
        hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::None, &many_deps_fwd),
        hash_merkle_node("//a:t", &seed, &glob, &intr, NodeContentDigest::None, &many_deps_rev)
    );

    // 2. diff_sorted_entries: hits Ordering::Less, Ordering::Greater, Ordering::Equal inside loop.
    let base_e = vec![
        ("//a:rem", [1u8; 32], true),
        ("//c:same", [2u8; 32], true),
        ("//d:mod", [3u8; 32], true),
        ("//z:tail_rem", [4u8; 32], true),
    ];
    let head_e = vec![
        ("//b:add", [9u8; 32], true),
        ("//c:same", [2u8; 32], true),
        ("//d:mod", [8u8; 32], true),
    ];
    let d = diff_sorted_entries(&base_e, &head_e, |e| e.0, |e| &e.1, |e| e.2).unwrap();
    assert_eq!(d.removed, vec!["//a:rem", "//z:tail_rem"]);
    assert_eq!(d.added, vec!["//b:add"]);
    assert_eq!(d.modified, vec!["//d:mod"]);

    // 3. csr_neighbors bounds guard on both inverted (s > e) and out-of-range (e > edges.len()).
    assert!(csr_neighbors(&[0, 2, 1], &[0, 0], 1).is_empty());
    assert!(csr_neighbors(&[0, 5], &[0, 0], 0).is_empty());
    assert_eq!(csr_neighbors(&[0, 2], &[7, 8], 0), &[7, 8]);

    // 4. is_build_file / is_bzl_file positive & negative.
    assert!(is_build_file("BUILD"));
    assert!(is_build_file("a/BUILD.bazel"));
    assert!(!is_build_file("a/BUILD.txt"));
    assert!(is_bzl_file("defs.bzl"));
    assert!(is_bzl_file("a/b.bzl"));
    assert!(!is_bzl_file("a/b.rs"));

    // 5. ext_repo_matches & build_external_pushdown_regex.
    assert!(!ext_repo_matches("", "foo"));
    assert!(!ext_repo_matches("foo", ""));
    assert!(ext_repo_matches("foo", "foo"));
    assert!(ext_repo_matches("foo+1.0", "foo"));
    assert!(ext_repo_matches("foo~1.0", "foo"));
    assert!(ext_repo_matches("mod+ext+foo", "foo"));
    assert!(ext_repo_matches("mod~ext~foo", "foo"));
    assert!(!ext_repo_matches("foobar", "foo"));
    assert!(!ext_repo_matches("barfoo", "foo"));
    assert!(!ext_repo_matches("a+b+c", "b"));
    assert_eq!(
        build_external_pushdown_regex(&["foo".into(), "bar".into()]),
        "^@@([^/]*[+~])?(foo|bar)([+~][^/]*)?//"
    );

    // 6. target_matches_filter: include_tags, manual exemption, non-manual exclude_tags.
    let allow_t1 = |lbl: &str| lbl == "//p:t1";
    let f_inc = TargetFilter {
        rule_classes: &[],
        include_tags: &["smoke".into()],
        exclude_tags: &["manual".into(), "flaky".into()],
        allow_manual_label: &allow_t1,
        drop_test_suites: true,
    };
    assert!(target_matches_filter(
        "//p:t1",
        "rust_test",
        &["smoke".into(), "manual".into()],
        &f_inc
    ));
    assert!(!target_matches_filter("//p:t1", "rust_test", &["unit".into()], &f_inc));
    assert!(!target_matches_filter(
        "//p:t1",
        "rust_test",
        &["smoke".into(), "flaky".into()],
        &f_inc
    ));
    assert!(!target_matches_filter(
        "//p:t2",
        "rust_test",
        &["smoke".into(), "manual".into()],
        &f_inc
    ));

    // 7. is_test_rule_class & is_buildable_rule_class.
    assert!(is_test_rule_class("rust_test"));
    assert!(is_test_rule_class("sh test"));
    assert!(!is_test_rule_class("rust_library"));
    assert!(is_buildable_rule_class("rust_library"));
    assert!(!is_buildable_rule_class("string_flag"));
    assert!(!is_buildable_rule_class("filegroup"));
    assert!(!is_buildable_rule_class("alias"));
    assert!(!is_buildable_rule_class(""));

    // 8. precheck_mq_path: lockfile, .mq.toml, root global, barrier globs w/ blanks, unknown pkg, module_ref, clean.
    let mut mod_refs = HashSet::new();
    mod_refs.insert("deps/defs.bzl".to_string());
    let bglobs = vec!["   ".to_string(), "deploy/**".to_string()];
    assert!(matches!(
        precheck_mq_path("MODULE.bazel.lock", &[], &[], &mod_refs, |_| true),
        Some((BarrierClass::Structural, _))
    ));
    assert!(matches!(
        precheck_mq_path(".mq.toml", &[], &[], &mod_refs, |_| true),
        Some((BarrierClass::Structural, _))
    ));
    assert!(matches!(
        precheck_mq_path("deploy/prod.yaml", &[], &bglobs, &mod_refs, |_| true),
        Some((BarrierClass::Structural, _))
    ));
    assert!(matches!(
        precheck_mq_path("newpkg/BUILD.bazel", &[], &[], &mod_refs, |p| p == "known"),
        Some((BarrierClass::Structural, _))
    ));
    assert!(matches!(
        precheck_mq_path("deps/defs.bzl", &[], &[], &mod_refs, |_| true),
        Some((BarrierClass::ModuleRef, _))
    ));
    assert_eq!(
        precheck_mq_path("known/lib.rs", &[], &bglobs, &mod_refs, |p| p == "known"),
        None
    );

    // 9. validate_mq_item_paths: paths-only and file_changes-only both succeed; mismatch fails.
    let (ps, cs) = validate_mq_item_paths(&["a/b.rs".into()], &[]).unwrap();
    assert_eq!(ps.len(), 1);
    assert!(cs.is_empty());
    let (ps2, cs2) =
        validate_mq_item_paths(&[], &[("M".into(), "a/b.rs".into())]).unwrap();
    assert!(ps2.is_empty());
    assert_eq!(cs2.len(), 1);
    assert!(validate_mq_item_paths(&["a/b.rs".into()], &[("M".into(), "c/d.rs".into())]).is_err());

    // 10. classify_mq_item: ignored, manual test in/out of suite, buildable vs non-buildable, rule_class test.
    let empty_set: BTreeSet<String> = BTreeSet::new();
    let mut ignore_set: HashSet<String> = HashSet::new();
    ignore_set.insert("//p:ignored_by_set".into());
    let meta = |label: &'static str, rc: &'static str| MqTargetMeta {
        label,
        rule_class: rc,
        is_test: false,
        is_manual: false,
        is_suite: false,
        is_mq_barrier: false,
        is_mq_always_verify: false,
        is_mq_ignore_affected: false,
        in_explicit_suite: false,
    };
    let mut t_ign = meta("//p:ign_flag", "rust_test");
    t_ign.is_mq_ignore_affected = true;
    let t_ign_set = meta("//p:ignored_by_set", "rust_test");
    let t_rc_test = meta("//p:rc_test", "rust_test"); // is_test=false, detected via rule_class!
    let mut t_flag_test = meta("//p:custom_check", "filegroup"); // is_test=true, non-_test rc!
    t_flag_test.is_test = true;
    let mut t_man_suite = meta("//p:man_suite_test", "rust_test");
    t_man_suite.is_test = true;
    t_man_suite.is_manual = true;
    t_man_suite.in_explicit_suite = true;
    let mut t_man_lib = meta("//p:man_lib", "rust_library");
    t_man_lib.is_manual = true;
    let t_fg = meta("//p:fg", "filegroup");
    let t_lib = meta("//p:lib", "rust_library");

    let impact = classify_mq_item(
        None,
        false,
        [
            t_ign,
            t_ign_set,
            t_rc_test,
            t_flag_test,
            t_man_suite,
            t_man_lib,
            t_fg,
            t_lib,
        ],
        &empty_set,
        &empty_set,
        &ignore_set,
    );
    assert_eq!(impact.mode, ImpactMode::Scoped);
    assert!(!impact.affected.contains(&"//p:ign_flag".to_string()));
    assert!(!impact.affected.contains(&"//p:ignored_by_set".to_string()));
    assert!(impact.affected.contains(&"//p:fg".to_string()));
    assert!(impact.verify.contains(&"//p:rc_test".to_string()));
    assert!(impact.verify.contains(&"//p:custom_check".to_string()));
    assert!(impact.verify.contains(&"//p:man_suite_test".to_string()));
    assert!(impact.verify.contains(&"//p:lib".to_string()));
    assert!(!impact.verify.contains(&"//p:man_lib".to_string()));
    assert!(!impact.verify.contains(&"//p:fg".to_string()));
}
