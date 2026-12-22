//! Boundary Value Analysis (BVA), hostile-input framing resilience, multi-config cquery
//! ingestion, and pushdown regex lexical escaping tests.
//!
//! (Randomized Merkle/SCC differential & permutation tests were collapsed into
//! `tests/nemesis_model.rs::nemesis_merkle_scc_mutation_and_permutation_oracle`.)

use std::collections::BTreeSet;
use std::io::Cursor;

use bazel_delta::bzlmod::{BzlmodDigests, build_external_pushdown_query};
use bazel_delta::graph::BuildGraph;
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::proto::{
    Configuration, ConfiguredRuleInput, ConfiguredTarget, CqueryResult, Rule, StreamedCqueryReader,
    StreamedProtoReader, Target, target_type,
};
use bazel_delta::snapshot::{DiffFilter, Snapshot, diff_snapshots};
use prost::Message;

fn build_wide_graph(width: usize, deps_for_last: usize, mutate_idx: Option<usize>) -> BuildGraph {
    let mut g = BuildGraph::with_capacity(width + 1);
    for i in 0..width {
        let rc = if mutate_idx == Some(i) {
            "rust_library_mut"
        } else {
            "rust_library"
        };
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(format!("//pkg:t{i}")),
                    rule_class: Some(rc.to_string()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }
    if deps_for_last > 0 && width >= deps_for_last {
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some("//pkg:fanin".into()),
                    rule_class: Some("rust_binary".into()),
                    rule_input: (0..deps_for_last).map(|i| format!("//pkg:t{i}")).collect(),
                    ..Default::default()
                }),
                ..Default::default()
            },
            None,
        );
    }
    g.build_reverse_edges();
    g
}

/// BVA: Exact boundary values for level widths (`0, 1, 63, 64, 65` across serial↔Rayon threshold)
/// AND dependency counts (`7, 8, 9` across `hash_merkle_node` stack-buffer threshold), asserting
/// non-trivial mutation detection (a constant-hash bug cannot pass!).
#[test]
fn bva_empty_single_and_parallel_threshold_boundaries() {
    for width in [0usize, 1, 63, 64, 65] {
        let g = build_wide_graph(width, 0, None);
        let h = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
        assert_eq!(h.node_hashes.len(), width);
        let s = Snapshot::from_graph(&g, &h, true);
        assert!(diff_snapshots(&s, &s, &DiffFilter::default()).impacted().is_empty());

        if width > 0 {
            let g_mut = build_wide_graph(width, 0, Some(width - 1));
            let h_mut = compute_graph_hashes(&g_mut, &HashConfig::default()).unwrap();
            let s_mut = Snapshot::from_graph(&g_mut, &h_mut, true);
            assert_eq!(
                diff_snapshots(&s, &s_mut, &DiffFilter::default()).impacted(),
                vec![format!("//pkg:t{}", width - 1)]
            );
        }
    }

    // Stack-buffer boundary (<= 8 vs > 8 deps in `merkle::hash_merkle_node` / `hasher::hash_single_node`)
    for fanin in [7usize, 8, 9] {
        let g1 = build_wide_graph(fanin, fanin, None);
        let g2 = build_wide_graph(fanin, fanin, Some(fanin - 1));
        let s1 = Snapshot::from_graph(&g1, &compute_graph_hashes(&g1, &HashConfig::default()).unwrap(), true);
        let s2 = Snapshot::from_graph(&g2, &compute_graph_hashes(&g2, &HashConfig::default()).unwrap(), true);
        let diff = diff_snapshots(&s1, &s2, &DiffFilter::default());
        let imp: BTreeSet<&str> = diff.impacted().into_iter().collect();
        assert!(imp.contains("//pkg:fanin") && imp.contains(format!("//pkg:t{}", fanin - 1).as_str()));
    }
}

/// Hostile-input resilience: truncated varints, varint overflow, oversized proto frame caps
/// (both query and cquery readers), and corrupt `MODULE.bazel.lock` JSON never panic or OOM.
#[test]
fn hostile_input_resilience() {
    let mut r1 = StreamedProtoReader::new(Cursor::new(vec![0x80u8]));
    assert!(r1.next_target().is_err());

    let mut r2 = StreamedProtoReader::new(Cursor::new(vec![0x80u8; 12]));
    assert!(r2.next_target().is_err());

    // Oversized frame length (> 64 MiB cap) -> clean InvalidData without allocating!
    let mut huge_len = Vec::new();
    prost::encoding::encode_varint(128 * 1024 * 1024u64, &mut huge_len);
    let mut r3 = StreamedProtoReader::new(Cursor::new(huge_len.clone()));
    assert!(r3.next_target().is_err());
    let mut rc = StreamedCqueryReader::new(Cursor::new(huge_len));
    assert!(rc.next_result().is_err());

    // Corrupt MODULE.bazel.lock JSON -> safe non-zero sentinel global_digest, no panic
    let d = BzlmodDigests::from_lockfile_bytes(b"{not valid json!!!");
    assert!(d.repo_digests.is_empty());
    assert_ne!(d.global_digest, [0u8; 32]);
}

/// Multi-configuration cquery targets (same label `//pkg:lib` built under both `target` and `exec`
/// configurations): mutating the FIRST configuration must NOT be overwritten by the SECOND.
#[test]
fn cquery_multi_configuration_preserves_both_configs() {
    let build_cquery_wire = |exec_dep: &str| -> Vec<u8> {
        let chunk = CqueryResult {
            configurations: vec![
                Configuration {
                    id: Some(1),
                    mnemonic: Some("k8-opt-exec".into()),
                    platform_name: Some("//:linux_x86_64".into()),
                    checksum: Some("exec_cfg_hash".into()),
                    is_tool: Some(true),
                },
                Configuration {
                    id: Some(2),
                    mnemonic: Some("k8-fastbuild".into()),
                    platform_name: Some("//:macos_arm64".into()),
                    checksum: Some("target_cfg_hash".into()),
                    is_tool: Some(false),
                },
            ],
            results: vec![
                ConfiguredTarget {
                    target: Some(Target {
                        r#type: Some(target_type::RULE),
                        rule: Some(Rule {
                            name: Some("//pkg:lib".into()),
                            rule_class: Some("rust_library".into()),
                            configured_rule_input: vec![ConfiguredRuleInput {
                                label: Some(exec_dep.into()),
                                configuration_checksum: Some("exec_cfg_hash".into()),
                                configuration_id: Some(1),
                            }],
                            ..Default::default()
                        }),
                        ..Default::default()
                    }),
                    configuration: None,
                    configuration_id: Some(1),
                },
                ConfiguredTarget {
                    target: Some(Target {
                        r#type: Some(target_type::RULE),
                        rule: Some(Rule {
                            name: Some("//pkg:lib".into()),
                            rule_class: Some("rust_library".into()),
                            configured_rule_input: vec![ConfiguredRuleInput {
                                label: Some("//pkg:target_dep".into()),
                                configuration_checksum: Some("target_cfg_hash".into()),
                                configuration_id: Some(2),
                            }],
                            ..Default::default()
                        }),
                        ..Default::default()
                    }),
                    configuration: None,
                    configuration_id: Some(2),
                },
            ],
        };
        let mut wire = Vec::new();
        chunk.encode_length_delimited(&mut wire).unwrap();
        wire
    };

    let mut r1 = StreamedCqueryReader::new(Cursor::new(build_cquery_wire("//pkg:exec_dep_v1")));
    let mut r2 = StreamedCqueryReader::new(Cursor::new(build_cquery_wire("//pkg:exec_dep_v2")));
    let g1 = BuildGraph::from_streamed_cquery(&mut r1, None).unwrap();
    let g2 = BuildGraph::from_streamed_cquery(&mut r2, None).unwrap();

    let s1 = Snapshot::from_graph(&g1, &compute_graph_hashes(&g1, &HashConfig::default()).unwrap(), true);
    let s2 = Snapshot::from_graph(&g2, &compute_graph_hashes(&g2, &HashConfig::default()).unwrap(), true);
    assert_eq!(
        diff_snapshots(&s1, &s2, &DiffFilter::default()).impacted(),
        vec!["//pkg:lib"]
    );
}

/// Adversarial test: regex metacharacters (`.` and `+`) in Bzlmod repo names must be escaped.
#[test]
fn pushdown_query_escapes_regex_metacharacters() {
    let q = build_external_pushdown_query(
        &[
            "crates__serde-1.0.219".to_string(),
            "rules_rust+".to_string(),
        ],
        "//...:*",
    );
    assert!(q.contains(r"crates__serde-1\.0\.219"));
    assert!(q.contains(r"rules_rust\+"));
    assert!(q.starts_with("//...:* + rdeps(//..., filter("));
}
