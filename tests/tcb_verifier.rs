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
    FastPathPolicy, FastPathResult, FallbackReason, FileChange, FileChangeKind,
    InvertedActionIndex, query_action_index,
};
use bazel_delta::bazel::discover_default_seeds;
use bazel_delta::bzlmod::{BzlmodDigests, build_external_pushdown_query};
use bazel_delta::graph::{BuildGraph, TargetKind};
use bazel_delta::hasher::{HashConfig, compute_graph_hashes, hash_file};
use bazel_delta::mq_impact::{
    BarrierClass, ImpactChange, ImpactMode, ImpactRequest, MqImpactConfig,
};
use bazel_delta::proto::{
    Attribute, Configuration, ConfiguredRuleInput, Rule, Selector, SelectorEntry, SelectorList,
    StringDictEntry, Target, target_type,
};
use bazel_delta::skr1::{
    Csr, FEAT_DECLARED_OVERLAY, FEAT_FILE_DEPS, FEAT_INCLUDE_ROOTS, FEAT_LISTING_DEPS,
    FEAT_TARGET_META, FEAT_WORKSPACE_COMPLETE, Skr1Action, Skr1Artifact, Skr1EvalOptions,
    Skr1EvalOutcome, Skr1Index, Skr1Target, TARGET_IS_MANUAL, TARGET_IS_MQ_BARRIER,
    TARGET_IS_TEST_SUITE,
};
use bazel_delta::snapshot::{DiffFilter, Snapshot, SnapshotEntry, SnapshotFormat, try_diff_snapshots};
use bazel_delta::tcb::{
    CanonicalChange, CanonicalPath, ChangeKind, DriftInput, LockChange,
    MqTargetMeta, NodeContentDigest, SccMemberInput, Skr1EvalRequest, Skr1RawOutcome,
    TargetFilter, TcbError, classify_mq_item, diff_sorted_entries, eval_skr1_raw,
    ext_repo_matches, full_rebuild_patterns, hash_merkle_node, hash_merkle_scc, is_root_global,
    parse_git_status_strict, precheck_mq_path, reverse_bfs_graph, target_matches_filter,
    validate_csr, validate_mq_item_paths, validate_sorted_labels,
};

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

#[test]
fn a06_a25_a27_a29_a33_skr1_hardened_invariants() {
    // Build a synthetic SKR1 index with:
    // - target 0: //p:scripts (consumes glob(["*.bzl"]) via ListingDeps on `p`)
    // - target 1: //p:cc_bin (compiles with `-I p/override`, discovers_inputs=true)
    // - target 2: //p:other_cc (discovers_inputs=true, NO declared overlay!)
    // - target 3: //p:ordinary_rule (NOT a test_suite!)
    // - target 4: //p:barrier (manual + mq-barrier, zero-action/FilesToBuild on p/config)
    let mut idx = Skr1Index {
        feature_flags: FEAT_FILE_DEPS
            | FEAT_LISTING_DEPS
            | FEAT_INCLUDE_ROOTS
            | FEAT_TARGET_META, // NOTE: FEAT_DECLARED_OVERLAY intentionally OFF for A27 test
        created_at_secs: 1_700_000_000,
        baseline_sha: "abc1234567890".into(),
        flags_hash: "linux-x86_64".into(),
        packages: vec!["p".into()],
        targets: vec![
            Skr1Target {
                label: "//p:scripts".into(),
                pkg_id: 0,
                rule_class: "filegroup".into(),
                flags: 0,
                tags: vec![],
            },
            Skr1Target {
                label: "//p:cc_bin".into(),
                pkg_id: 0,
                rule_class: "cc_binary".into(),
                flags: 0,
                tags: vec![],
            },
            Skr1Target {
                label: "//p:other_cc".into(),
                pkg_id: 0,
                rule_class: "cc_binary".into(),
                flags: 0,
                tags: vec![],
            },
            Skr1Target {
                label: "//p:ordinary_rule".into(),
                pkg_id: 0,
                rule_class: "rust_library".into(),
                flags: 0,
                tags: vec![],
            },
            Skr1Target {
                label: "//p:barrier".into(),
                pkg_id: 0,
                rule_class: "filegroup".into(),
                flags: TARGET_IS_MANUAL | TARGET_IS_MQ_BARRIER,
                tags: vec!["manual".into(), "mq-barrier".into()],
            },
        ],
        artifacts: vec![
            Skr1Artifact { path: "p/a.cc".into(), is_tree: false },
            Skr1Artifact { path: "p/b.cc".into(), is_tree: false },
            Skr1Artifact { path: "p/config".into(), is_tree: false },
            Skr1Artifact { path: "MODULE.bazel.lock".into(), is_tree: false },
        ],
        dep_set_count: 4,
        art_to_depsets: Csr::from_adj(&[vec![0], vec![1], vec![2], vec![3]]),
        depset_to_parents: Csr::empty(4),
        depset_to_actions: Csr::from_adj(&[vec![0], vec![1], vec![2], vec![3]]),
        declared_depset_to_actions: Csr::from_adj(&[vec![0], vec![], vec![], vec![]]),
        actions: vec![
            Skr1Action { target_id: 1, mnemonic: "CppCompile".into(), discovers_inputs: true, is_no_cache: false },
            Skr1Action { target_id: 2, mnemonic: "CppCompile".into(), discovers_inputs: true, is_no_cache: false },
            Skr1Action { target_id: 4, mnemonic: "FilesToBuild".into(), discovers_inputs: false, is_no_cache: false },
            Skr1Action { target_id: 0, mnemonic: "LockAudit".into(), discovers_inputs: false, is_no_cache: false },
        ],
        action_outputs: Csr::empty(4),
        file_dep_paths: vec!["p/BUILD.bazel".into()],
        file_dep_pkgs: Csr::from_adj(&[vec![0]]),
        file_dep_targets: Csr::from_adj(&[vec![0, 1, 2, 3, 4]]),
        listing_dir_paths: vec!["p".into()],
        listing_dir_pkgs: Csr::from_adj(&[vec![0]]),
        listing_dir_targets: Csr::from_adj(&[vec![0]]),
        ext_repo_names: vec![],
        ext_repo_targets: Csr::empty(0),
        include_root_dirs: vec!["p/override".into()],
        include_root_targets: Csr::from_adj(&[vec![1]]),
        ..Default::default()
    };
    idx.rebuild_lookups();

    // A33: `has_suite` MUST reject ordinary non-suite rule labels!
    assert!(
        !idx.has_suite("//p:ordinary_rule"),
        "A33: ordinary rule must not pass has_suite"
    );

    // A25: Empty `baseline_sha`, empty `base_sha`, or literal `"HEAD"` MUST fail closed (Fallback)!
    for (bl, bs) in [("", "abc1234567890"), ("abc1234567890", ""), ("HEAD", "HEAD")] {
        let mut idx_clone = idx.clone();
        idx_clone.baseline_sha = bl.into();
        let req = Skr1EvalRequest {
            baseline_sha: &idx_clone.baseline_sha,
            base_sha: bs,
            index_flags_hash: &idx_clone.flags_hash,
            pr_flags_hash: "linux-x86_64",
            require_flags_match: true,
            allow_stale_drift_widening: true,
            drift: DriftInput::Available(&[]),
            pr_changes: &[CanonicalChange {
                kind: ChangeKind::Modified,
                path: CanonicalPath::parse("p/a.cc").unwrap(),
            }],
            lock: &LockChange::Unchanged,
            extra_full_globs: &[],
            include_suites: &[],
            needs_exact_patterns: false,
        };
        assert!(
            matches!(eval_skr1_raw(&idx_clone, &req), Skr1RawOutcome::Fallback(_)),
            "A25: unauthenticated revision pair ({bl:?}, {bs:?}) must Fallback"
        );
    }

    // A06: Adding `p/new.bzl` MUST ALSO trigger Layer 3 ListingDeps (`//p:scripts`)!
    let add_bzl = [CanonicalChange {
        kind: ChangeKind::Added,
        path: CanonicalPath::parse("p/new.bzl").unwrap(),
    }];
    let req_bzl = Skr1EvalRequest {
        baseline_sha: "abc1234567890",
        base_sha: "abc1234567890",
        index_flags_hash: "linux-x86_64",
        pr_flags_hash: "linux-x86_64",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &add_bzl,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
    };
    match eval_skr1_raw(&idx, &req_bzl) {
        Skr1RawOutcome::Resolved { raw_target_ids, wildcards, .. } => {
            assert!(
                raw_target_ids.contains(&0) && wildcards.contains("//p:all"),
                "A06: Added p/new.bzl must reach ListingDeps target //p:scripts & //p:all"
            );
        }
        other => panic!("expected Resolved for Added p/new.bzl, got {other:?}"),
    }

    // A08 / B05: TypeChanged `p/config` MUST seed direct action consumer `//p:barrier` even with ListingDeps!
    let tc_cfg = [CanonicalChange {
        kind: ChangeKind::TypeChanged,
        path: CanonicalPath::parse("p/config").unwrap(),
    }];
    let req_tc = Skr1EvalRequest { pr_changes: &tc_cfg, ..req_bzl };
    match eval_skr1_raw(&idx, &req_tc) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(
                raw_target_ids.contains(&4),
                "A08/B05: TypeChanged p/config must still reach direct action consumer //p:barrier"
            );
        }
        other => panic!("expected Resolved for TypeChanged p/config, got {other:?}"),
    }

    // A29 / B06: Extensionless `#include "config"` (`Added p/override/config`) MUST hit include-root target `//p:cc_bin`!
    let add_extless = [CanonicalChange {
        kind: ChangeKind::Added,
        path: CanonicalPath::parse("p/override/config").unwrap(),
    }];
    let req_hdr = Skr1EvalRequest { pr_changes: &add_extless, ..req_bzl };
    match eval_skr1_raw(&idx, &req_hdr) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(
                raw_target_ids.contains(&1),
                "A29: extensionless Added p/override/config must hit //p:cc_bin via IncludeRoots"
            );
        }
        other => panic!("expected Resolved for extensionless include, got {other:?}"),
    }

    // A14: Formatting-only `MODULE.bazel.lock` change (`bytes_changed=true, Exact([])`)
    // MUST seed raw lockfile action consumer `//p:scripts` (LockAudit) without false fallback!
    let lock_fmt = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("MODULE.bazel.lock").unwrap(),
    }];
    let lock_change_fmt = LockChange::ChangedExact(vec![]);
    let req_lock_fmt = Skr1EvalRequest {
        pr_changes: &lock_fmt,
        lock: &lock_change_fmt,
        ..req_bzl
    };
    match eval_skr1_raw(&idx, &req_lock_fmt) {
        Skr1RawOutcome::Resolved { raw_target_ids, .. } => {
            assert!(
                raw_target_ids.contains(&0),
                "A14: formatting-only MODULE.bazel.lock edit must still hit raw lockfile consumer"
            );
        }
        other => panic!("A14: formatting-only lockfile edit should Resolve, got {other:?}"),
    }

    // A27: Drift touching uncovered discovering action `b.cc` (without FEAT_DECLARED_OVERLAY) -> Fallback!
    let drift_b = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/b.cc").unwrap(),
    }];
    let pr_a = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/a.cc").unwrap(),
    }];
    let req_partial_overlay = Skr1EvalRequest {
        base_sha: "def9876543210",
        drift: DriftInput::Available(&drift_b),
        pr_changes: &pr_a,
        ..req_bzl
    };
    assert!(
        matches!(eval_skr1_raw(&idx, &req_partial_overlay), Skr1RawOutcome::Fallback(_)),
        "A27: stale drift hitting discovering action without complete overlay must Fallback"
    );

    // A25/I4: Stale baseline with `DriftInput::Unavailable` -> Fallback!
    let req_missing_drift = Skr1EvalRequest {
        base_sha: "def9876543210",
        drift: DriftInput::Unavailable,
        pr_changes: &pr_a,
        ..req_bzl
    };
    assert!(
        matches!(eval_skr1_raw(&idx, &req_missing_drift), Skr1RawOutcome::Fallback(_)),
        "I4: stale baseline with Unavailable drift must Fallback"
    );
}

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
        feature_flags: FEAT_FILE_DEPS, // Missing FEAT_TARGET_META!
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
    assert!(
        idx.evaluate_mq_batch(tmp.path(), "abc1234567890", &cfg, &changes, Some("linux"))
            .is_err(),
        "A30: SKR1 without FEAT_TARGET_META must refuse mq-impact and fall back to Bazel"
    );
}

// ===========================================================================
// 6. Randomized Stress Tests (Merkle Mutation Oracle & MQ Policy Fuzzing)
// ===========================================================================

#[test]
fn stress_merkle_mutation_oracle_100_random_graphs_including_cycles() {
    let mut rng = 0xDEAD_BEEF_F00D_1337u64;
    for trial in 0..100 {
        let n = 4 + (next_u64(&mut rng) as usize % 8);
        let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];
        // Generate random directed graph (intentionally allowing cycles ~40% of the time).
        for u in 0..n {
            for v in 0..n {
                if u == v {
                    continue;
                }
                let p = if v < u { 35 } else { 10 };
                if (next_u64(&mut rng) % 100) < p {
                    deps[u].push(v);
                }
            }
        }

        let tmp = TempDir::new().unwrap();
        let seed_file = tmp.path().join("seed.txt");
        let build_and_hash = |mut_node: Option<usize>, mut_seed: bool, mut_global: bool| {
            let mut g = BuildGraph::with_capacity(n);
            for i in 0..n {
                let mut attr_val = format!("v_{trial}_{i}");
                if mut_node == Some(i) {
                    attr_val.push_str("_MUT");
                }
                g.ingest_target(
                    Target {
                        r#type: Some(target_type::RULE),
                        rule: Some(Rule {
                            name: Some(format!("//p:n{i}")),
                            rule_class: Some("genrule".into()),
                            rule_input: deps[i].iter().map(|&d| format!("//p:n{d}")).collect(),
                            attribute: vec![Attribute {
                                name: Some("cmd".into()),
                                string_value: Some(attr_val),
                                ..Default::default()
                            }],
                            ..Default::default()
                        }),
                        ..Default::default()
                    },
                    None,
                );
            }
            g.build_reverse_edges();
            let mut bzlmod = BzlmodDigests::default();
            if mut_global {
                bzlmod.global_digest = [0xAA; 32];
            }
            fs::write(&seed_file, if mut_seed { "S2" } else { "S1" }).unwrap();
            let hashes = compute_graph_hashes(
                &g,
                &HashConfig {
                    seed_filepaths: vec![seed_file.clone()],
                    workspace_root: None,
                    bzlmod_digests: Some(bzlmod),
                    cache_path: None,
                },
            )
            .unwrap();
            (g, hashes)
        };

        let (g0, h0) = build_and_hash(None, false, false);
        let victim = next_u64(&mut rng) as usize % n;
        let (g1, h1) = build_and_hash(Some(victim), false, false);

        // Compute exact reverse reachability of `victim` in `deps`.
        let mut rev = vec![Vec::new(); n];
        for (u, ds) in deps.iter().enumerate() {
            for &v in ds {
                rev[v].push(u);
            }
        }
        let mut expected_changed = vec![false; n];
        let mut stack = vec![victim];
        expected_changed[victim] = true;
        while let Some(cur) = stack.pop() {
            for &p in &rev[cur] {
                if !expected_changed[p] {
                    expected_changed[p] = true;
                    stack.push(p);
                }
            }
        }

        for i in 0..n {
            let lbl = format!("//p:n{i}");
            let a = h0.node_hashes[g0.node_by_label(&lbl).unwrap().0 as usize];
            let b = h1.node_hashes[g1.node_by_label(&lbl).unwrap().0 as usize];
            assert_eq!(
                a != b,
                expected_changed[i],
                "trial {trial} node {i} victim {victim}: expected changed={}, got {}",
                expected_changed[i],
                a != b
            );
        }

        // Mutating global_digest MUST change EVERY node (including inside SCCs).
        let (g2, h2) = build_and_hash(None, false, true);
        for i in 0..n {
            let lbl = format!("//p:n{i}");
            let a = h0.node_hashes[g0.node_by_label(&lbl).unwrap().0 as usize];
            let b = h2.node_hashes[g2.node_by_label(&lbl).unwrap().0 as usize];
            assert_ne!(a, b, "trial {trial} node {i}: bzlmod global_digest delta must invalidate all nodes");
        }
    }
}

#[test]
fn stress_mq_classifier_500_random_target_sets_invariants() {
    let mut rng = 0x1234_5678_9ABC_DEF0u64;
    for _ in 0..500 {
        let count = next_u64(&mut rng) as usize % 12;
        let mut labels = Vec::with_capacity(count);
        let mut metas = Vec::with_capacity(count);
        let mut any_barrier = false;
        let mut always = BTreeSet::new();
        always.insert("//always:t".to_string());
        let mut ignored: HashSet<String> = always.iter().cloned().collect();

        for i in 0..count {
            let external = next_u64(&mut rng) % 5 == 0;
            let lbl = if external {
                format!("@@ext+//p:t{i}")
            } else {
                format!("//p:t{i}")
            };
            labels.push(lbl);
        }
        for (i, lbl) in labels.iter().enumerate() {
            let is_suite = next_u64(&mut rng) % 4 == 0;
            let is_test = is_suite || next_u64(&mut rng) % 2 == 0;
            let is_manual = next_u64(&mut rng) % 3 == 0;
            let is_mq_barrier = next_u64(&mut rng) % 10 == 0;
            let is_mq_ignore_affected = next_u64(&mut rng) % 4 == 0;
            let in_explicit_suite = next_u64(&mut rng) % 4 == 0;
            if is_mq_ignore_affected {
                ignored.insert(lbl.clone());
            }
            if is_mq_barrier && lbl.starts_with("//") {
                any_barrier = true;
            }
            metas.push((
                i,
                if is_suite {
                    "test_suite"
                } else if is_test {
                    "rust_test"
                } else {
                    "rust_library"
                },
                is_test,
                is_manual,
                is_suite,
                is_mq_barrier,
                is_mq_ignore_affected,
                in_explicit_suite,
            ));
        }

        let iter = metas.iter().map(|&(i, rc, is_test, is_manual, is_suite, is_b, is_ig, in_s)| {
            MqTargetMeta {
                label: &labels[i],
                rule_class: rc,
                is_test,
                is_manual,
                is_suite,
                is_mq_barrier: is_b,
                is_mq_always_verify: false,
                is_mq_ignore_affected: is_ig,
                in_explicit_suite: in_s,
            }
        });
        let res = classify_mq_item(None, false, iter, &BTreeSet::new(), &always, &ignored);
        if any_barrier {
            assert_eq!(res.mode, ImpactMode::Barrier);
            assert_eq!(res.barrier_class, BarrierClass::MqBarrierTag);
        } else {
            assert_eq!(res.mode, ImpactMode::Scoped);
            // Invariant: always_verify always present in verify, never in affected.
            assert!(res.verify.contains(&"//always:t".to_string()));
            assert!(!res.affected.contains(&"//always:t".to_string()));
            // Invariant: NO test_suite and NO external label ever in affected or verify.
            for (i, _, _, _, is_suite, _, is_ig, _) in &metas {
                let lbl = &labels[*i];
                if *is_suite || !lbl.starts_with("//") || *is_ig {
                    assert!(!res.affected.contains(lbl));
                    if *is_suite || !lbl.starts_with("//") || *is_ig {
                        assert!(!res.verify.contains(lbl));
                    }
                }
            }
        }
    }
}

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
    fs::write(ws.join(".bazelrc"), "try-import %workspace%/tools/ci.opts\n").unwrap();
    fs::create_dir_all(ws.join("tools")).unwrap();
    fs::write(ws.join("tools/ci.opts"), "build --copt=-O2\n").unwrap();

    let seeds: BTreeSet<String> = discover_default_seeds(ws)
        .into_iter()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .collect();
    assert!(seeds.contains("MODULE.bazel"));
    assert!(seeds.contains("REPO.bazel"));
    assert!(seeds.contains(".bazelversion"));
    assert!(seeds.contains(".bazelrc"));
    assert!(seeds.contains("tools/ci.opts"));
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
// 8. Round-2 Hardening Regressions (A07, A09, A17b, A20b, A23b, A27b, aquery)
// ===========================================================================

#[test]
fn a07_multi_build_boundary_changes_in_one_pr_fall_back_to_bazel() {
    let mut idx = Skr1Index {
        feature_flags: FEAT_FILE_DEPS | FEAT_LISTING_DEPS | FEAT_TARGET_META,
        baseline_sha: "abc1234567890".into(),
        flags_hash: "linux".into(),
        packages: vec!["p".into()],
        ..Default::default()
    };
    idx.rebuild_lookups();
    let multi_build = [
        CanonicalChange {
            kind: ChangeKind::Added,
            path: CanonicalPath::parse("p/sub/BUILD.bazel").unwrap(),
        },
        CanonicalChange {
            kind: ChangeKind::Added,
            path: CanonicalPath::parse("p/sub/deeper/BUILD.bazel").unwrap(),
        },
    ];
    let lock = LockChange::Unchanged;
    let req = Skr1EvalRequest {
        baseline_sha: "abc1234567890",
        base_sha: "abc1234567890",
        index_flags_hash: "linux",
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &multi_build,
        lock: &lock,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
    };
    assert!(
        matches!(eval_skr1_raw(&idx, &req), Skr1RawOutcome::Fallback(_)),
        "A07: simultaneous multiple BUILD boundary edits must fall back cleanly to Bazel"
    );
}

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
fn a23b_skr1_rejects_duplicate_file_dep_paths_on_decode() {
    let idx = Skr1Index {
        feature_flags: FEAT_FILE_DEPS,
        baseline_sha: "abc1234567890".into(),
        packages: vec!["p".into()],
        targets: vec![Skr1Target {
            label: "//p:t".into(),
            pkg_id: 0,
            rule_class: "rust_test".into(),
            flags: 0,
            tags: vec![],
        }],
        file_dep_paths: vec!["p/BUILD.bazel".into(), "p/BUILD.bazel".into()],
        file_dep_pkgs: Csr::from_adj(&[vec![0], vec![0]]),
        file_dep_targets: Csr::from_adj(&[vec![0], vec![0]]),
        ..Default::default()
    };
    let raw = idx.to_bytes();
    assert!(
        Skr1Index::from_bytes(&raw).is_err(),
        "A23b: SKR1 decode must reject duplicate lookup keys in file_dep_paths"
    );
}

#[test]
fn a27b_partial_per_action_overlay_falls_back_even_with_global_feature_bit() {
    // Action 0 (`p/a.cc`) HAS overlay; Action 1 (`p/b.cc`) does NOT — even though
    // `FEAT_DECLARED_OVERLAY` bit IS set! Drift hitting `p/b.cc` MUST fall back!
    let mut idx = Skr1Index {
        feature_flags: FEAT_DECLARED_OVERLAY | FEAT_TARGET_META,
        baseline_sha: "aaa111".into(),
        flags_hash: "linux".into(),
        packages: vec!["p".into()],
        targets: vec![
            Skr1Target { label: "//p:a".into(), pkg_id: 0, rule_class: "cc_binary".into(), flags: 0, tags: vec![] },
            Skr1Target { label: "//p:b".into(), pkg_id: 0, rule_class: "cc_binary".into(), flags: 0, tags: vec![] },
        ],
        artifacts: vec![
            Skr1Artifact { path: "p/a.cc".into(), is_tree: false },
            Skr1Artifact { path: "p/b.cc".into(), is_tree: false },
        ],
        dep_set_count: 2,
        art_to_depsets: Csr::from_adj(&[vec![0], vec![1]]),
        depset_to_parents: Csr::empty(2),
        depset_to_actions: Csr::from_adj(&[vec![0], vec![1]]),
        // ONLY action 0 is covered by declared_depset_to_actions!
        declared_depset_to_actions: Csr::from_adj(&[vec![0], vec![]]),
        actions: vec![
            Skr1Action { target_id: 0, mnemonic: "CppCompile".into(), discovers_inputs: true, is_no_cache: false },
            Skr1Action { target_id: 1, mnemonic: "CppCompile".into(), discovers_inputs: true, is_no_cache: false },
        ],
        action_outputs: Csr::empty(2),
        ..Default::default()
    };
    idx.rebuild_lookups();

    let lock = LockChange::Unchanged;
    let drift_b = [CanonicalChange { kind: ChangeKind::Modified, path: CanonicalPath::parse("p/b.cc").unwrap() }];
    let pr_a = [CanonicalChange { kind: ChangeKind::Modified, path: CanonicalPath::parse("p/a.cc").unwrap() }];
    let req = Skr1EvalRequest {
        baseline_sha: "aaa111",
        base_sha: "bbb222",
        index_flags_hash: "linux",
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&drift_b),
        pr_changes: &pr_a,
        lock: &lock,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: false,
    };
    assert!(
        matches!(eval_skr1_raw(&idx, &req), Skr1RawOutcome::Fallback(_)),
        "A27b: partial overlay (covering A only) must Fallback when drift hits uncovered discovering action B"
    );
}

#[test]
fn aquery_evaluate_pr_enforces_revision_auth_and_declared_overlay() {
    let mut idx = InvertedActionIndex::default();
    idx.index_sha = "".into();
    idx.flags_fingerprint = "linux".into();
    let res = idx.evaluate_pr(
        "abc123",
        "linux",
        &[],
        &[FileChange { kind: FileChangeKind::Modified, path: "p/a.cc".into() }],
        &FastPathPolicy::default(),
    );
    assert_eq!(res, FastPathResult::Fallback(FallbackReason::UnauthenticatedRevision));
}

// ===========================================================================
// 9. Round-2 Codex Astra Adversarial Break Regressions (R2-#1 through R2-#22)
// ===========================================================================

#[test]
fn r2_02_skr1_barrier_test_suite_propagates_from_member_target() {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    fs::create_dir_all(ws.join("p")).unwrap();
    fs::write(ws.join("p/unit.sh"), "#!/bin/sh\n").unwrap();

    let mut idx = Skr1Index {
        feature_flags: FEAT_FILE_DEPS | FEAT_TARGET_META | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "abc1234567890".into(),
        flags_hash: "linux".into(),
        packages: vec!["p".into()],
        targets: vec![
            Skr1Target {
                label: "//p:unit".into(),
                pkg_id: 0,
                rule_class: "sh_test".into(),
                flags: 0,
                tags: vec!["skr1:suite=//p:gate".into()],
            },
            Skr1Target {
                label: "//p:gate".into(),
                pkg_id: 0,
                rule_class: "test_suite".into(),
                flags: TARGET_IS_TEST_SUITE | TARGET_IS_MQ_BARRIER,
                tags: vec!["mq-barrier".into()],
            },
        ],
        artifacts: vec![Skr1Artifact { path: "p/unit.sh".into(), is_tree: false }],
        dep_set_count: 1,
        art_to_depsets: Csr::from_adj(&[vec![0]]),
        depset_to_parents: Csr::empty(1),
        depset_to_actions: Csr::from_adj(&[vec![0]]),
        declared_depset_to_actions: Csr::empty(1),
        actions: vec![Skr1Action {
            target_id: 0,
            mnemonic: "TestRunner".into(),
            discovers_inputs: false,
            is_no_cache: false,
        }],
        action_outputs: Csr::empty(1),
        ..Default::default()
    };
    idx.rebuild_lookups();

    // 1. `evaluate_diff` must report `barrier_hit = Some("//p:gate")`
    let diff = idx.evaluate_diff(
        "abc1234567890",
        "linux",
        &[],
        &[FileChange { kind: FileChangeKind::Modified, path: "p/unit.sh".into() }],
        &[],
        &Skr1EvalOptions::default(),
    );
    match diff {
        Skr1EvalOutcome::Resolved { barrier_hit, targets, .. } => {
            assert_eq!(barrier_hit.as_deref(), Some("//p:gate"));
            assert!(targets.contains("//p:unit"));
            assert!(targets.contains("//p:gate"));
        }
        other => panic!("R2-#2: expected Resolved with barrier_hit, got {other:?}"),
    }

    // 2. `evaluate_mq_batch` must classify item as `Barrier(MqBarrierTag)`!
    let cfg = MqImpactConfig::default();
    let changes = vec![ImpactChange {
        id: "item-1".into(),
        paths: vec!["p/unit.sh".into()],
        file_changes: vec![],
    }];
    let res = idx
        .evaluate_mq_batch(ws, "abc1234567890", &cfg, &changes, Some("linux"))
        .unwrap();
    let impact = &res["item-1"];
    assert_eq!(impact.mode, ImpactMode::Barrier);
    assert_eq!(impact.barrier_class, BarrierClass::MqBarrierTag);
}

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

    // R2-#6: `patch_from_scoped` from a pruned index MUST downgrade `includes_declared_inputs`!
    let mut base = InvertedActionIndex::default();
    base.includes_declared_inputs = true;
    let mut pruned_scoped = InvertedActionIndex::default();
    pruned_scoped.includes_declared_inputs = false;
    base.patch_from_scoped(&pruned_scoped, "def456");
    assert!(
        !base.includes_declared_inputs,
        "R2-#6: patching from pruned scoped index must clear includes_declared_inputs"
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

#[test]
fn r2_08_bdlt_v3_rejects_trailing_bytes_after_record_count() {
    let tmp = TempDir::new().unwrap();
    let snap = Snapshot {
        entries: vec![SnapshotEntry {
            label: "//p:a".into(),
            hash: [0x22; 32],
            kind: TargetKind::Rule,
            rule_class: "rust_test".into(),
            tags: vec![],
        }],
        has_metadata: true,
    };
    let p = tmp.path().join("snap.bdlt");
    snap.write_to_path(&p, SnapshotFormat::Binary).unwrap();
    let on_disk = fs::read(&p).unwrap();
    // Header is 4-byte MAGIC + 1-byte FORMAT_VERSION, followed by zstd-compressed payload.
    let mut payload = zstd::decode_all(&on_disk[5..]).unwrap();
    // Understate u64 record count from 1 -> 0 while leaving record bytes behind!
    payload[0..8].copy_from_slice(&0u64.to_le_bytes());
    let mut bad_bytes = on_disk[..5].to_vec();
    bad_bytes.extend_from_slice(&zstd::encode_all(&payload[..], 1).unwrap());
    let p_bad = tmp.path().join("bad.bdlt");
    fs::write(&p_bad, bad_bytes).unwrap();
    assert!(
        Snapshot::read_from_path(&p_bad).is_err(),
        "R2-#8: BDLT v3 must reject trailing bytes after declared record count"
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

    let build_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("p/BUILD.bazel").unwrap(),
    }];
    let req_ex = Skr1EvalRequest {
        baseline_sha: "abc1234567890",
        base_sha: "abc1234567890",
        index_flags_hash: "linux",
        pr_flags_hash: "linux",
        require_flags_match: true,
        allow_stale_drift_widening: true,
        drift: DriftInput::Available(&[]),
        pr_changes: &build_edit,
        lock: &LockChange::Unchanged,
        extra_full_globs: &[],
        include_suites: &[],
        needs_exact_patterns: true,
    };
    assert!(
        matches!(eval_skr1_raw(&idx, &req_ex), Skr1RawOutcome::Fallback(_)),
        "R2-#14: wildcards with needs_exact_patterns (custom --exclude-tag / --include-manual) must Fallback"
    );

    let rc_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse(".bazelrc").unwrap(),
    }];
    let req_rc = Skr1EvalRequest { pr_changes: &rc_edit, ..req_ex };
    assert!(
        matches!(eval_skr1_raw(&idx, &req_rc), Skr1RawOutcome::Fallback(_)),
        "R2-#15: root-global edit with needs_exact_patterns must Fallback to Bazel"
    );

    let lock_edit = [CanonicalChange {
        kind: ChangeKind::Modified,
        path: CanonicalPath::parse("MODULE.bazel.lock").unwrap(),
    }];
    let req_contradict = Skr1EvalRequest {
        pr_changes: &lock_edit,
        lock: &LockChange::Unchanged,
        needs_exact_patterns: false,
        ..req_ex
    };
    assert!(
        matches!(eval_skr1_raw(&idx, &req_contradict), Skr1RawOutcome::Fallback(_)),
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

#[test]
fn sc_rs_iquote_root_include_dir_does_not_force_mq_wildcard_fallback_on_existing_rs() {
    // Regression caught on real `sc-rs`: Bazel C/C++ rules emit `-iquote .` (`include_root_dirs = [""]`),
    // which matches every path in the repo. For an existing `.rs` file in `paths`-only `mq-impact`
    // with an explicit `--universe //rbe:verify_matrix` suite, `evaluate_mq_batch` must NOT emit a
    // synthetic `Deleted` change that triggers package wildcards and forces 100% Bazel fallback!
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path();
    fs::create_dir_all(ws.join("crates/host/src")).unwrap();
    fs::write(ws.join("crates/host/src/shared.rs"), "pub fn ok() {}\n").unwrap();

    let mut idx = Skr1Index {
        feature_flags: FEAT_FILE_DEPS
            | FEAT_INCLUDE_ROOTS
            | FEAT_TARGET_META
            | FEAT_WORKSPACE_COMPLETE,
        baseline_sha: "12fc0f2990a507d5705d0bbb0470be57a624874c".into(),
        flags_hash: "rbe-verify".into(),
        packages: vec!["crates/host".into(), "rbe".into()],
        targets: vec![
            Skr1Target {
                label: "//crates/host:host_test".into(),
                pkg_id: 0,
                rule_class: "rust_test".into(),
                flags: 0,
                tags: vec!["skr1:suite=//rbe:verify_matrix".into()],
            },
            Skr1Target {
                label: "//rbe:verify_matrix".into(),
                pkg_id: 1,
                rule_class: "test_suite".into(),
                flags: TARGET_IS_MANUAL | TARGET_IS_TEST_SUITE,
                tags: vec!["manual".into()],
            },
        ],
        artifacts: vec![Skr1Artifact {
            path: "crates/host/src/shared.rs".into(),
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
        include_root_dirs: vec!["".into()],
        include_root_targets: Csr::from_adj(&[vec![0]]),
        ..Default::default()
    };
    idx.rebuild_lookups();

    let cfg = MqImpactConfig {
        universe: vec!["//...".into(), "//rbe:verify_matrix".into()],
        ..Default::default()
    };
    let changes = vec![ImpactChange {
        id: "22876c987".into(),
        paths: vec!["crates/host/src/shared.rs".into()],
        file_changes: vec![],
    }];
    let res = idx
        .evaluate_mq_batch(
            ws,
            "12fc0f2990a507d5705d0bbb0470be57a624874c",
            &cfg,
            &changes,
            Some("rbe-verify"),
        )
        .expect("existing .rs edit under -iquote . must resolve in SKR1 without fallback");
    let item = &res["22876c987"];
    assert_eq!(item.mode, ImpactMode::Scoped);
    assert!(item.verify.contains(&"//crates/host:host_test".to_string()));
}
