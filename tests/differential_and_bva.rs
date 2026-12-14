//! Deterministic seeded differential oracle, permutation-invariance (`--order_output=no`),
//! Boundary Value Analysis (BVA), and hostile-input resilience tests.

use std::collections::{BTreeSet, VecDeque};
use std::io::Cursor;

use bazel_delta::bzlmod::BzlmodDigests;
use bazel_delta::graph::BuildGraph;
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::proto::{Rule, StreamedProtoReader, Target, encode_streamed_target, target_type};
use bazel_delta::snapshot::{DiffFilter, Snapshot, diff_snapshots};

/// Simple deterministic xorshift64 PRNG so every test run is 100% reproducible.
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }
}

/// Naive reference BFS reachability oracle (zero optimization, pure ground truth).
fn oracle_reverse_closure(num_nodes: usize, edges: &[(usize, usize)], seeds: &[usize]) -> BTreeSet<usize> {
    let mut rev = vec![Vec::new(); num_nodes];
    for &(from, to) in edges {
        rev[to].push(from);
    }
    let mut visited = BTreeSet::new();
    let mut q = VecDeque::new();
    for &s in seeds {
        if visited.insert(s) {
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &p in &rev[u] {
            if visited.insert(p) {
                q.push_back(p);
            }
        }
    }
    visited
}

fn build_synthetic_graph(num_nodes: usize, edges: &[(usize, usize)], mutated: &BTreeSet<usize>) -> BuildGraph {
    let mut deps_by_node = vec![Vec::new(); num_nodes];
    for &(from, to) in edges {
        deps_by_node[from].push(format!("//pkg:t{to}"));
    }
    let mut g = BuildGraph::with_capacity(num_nodes);
    for i in 0..num_nodes {
        let rc = if mutated.contains(&i) {
            "rust_library_mutated"
        } else {
            "rust_library"
        };
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(format!("//pkg:t{i}")),
                    rule_class: Some(rc.to_string()),
                    rule_input: deps_by_node[i].clone(),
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

/// Differential Oracle: Across 100 deterministic seeded random graphs (including diamonds,
/// disconnected components, and cycles), mutating a random subset of nodes MUST cause
/// `bazel-delta` to report the EXACT reverse-dependency closure of the naive BFS oracle.
#[test]
fn differential_oracle_100_seeded_random_graphs() {
    let mut rng = Rng(0xDEAD_BEEF_CAFE_BABEu64);

    for seed_idx in 0..100 {
        let n = 5 + rng.gen_range(80);
        let edge_count = rng.gen_range(n * 3 + 1);
        let mut edges = Vec::with_capacity(edge_count);
        for _ in 0..edge_count {
            let from = rng.gen_range(n);
            let to = rng.gen_range(n);
            if from != to {
                edges.push((from, to));
            }
        }

        let num_muts = 1 + rng.gen_range(3);
        let mut mutated = BTreeSet::new();
        for _ in 0..num_muts {
            mutated.insert(rng.gen_range(n));
        }

        let g1 = build_synthetic_graph(n, &edges, &BTreeSet::new());
        let g2 = build_synthetic_graph(n, &edges, &mutated);

        let h1 = compute_graph_hashes(&g1, &HashConfig::default()).unwrap();
        let h2 = compute_graph_hashes(&g2, &HashConfig::default()).unwrap();

        let s1 = Snapshot::from_graph(&g1, &h1, true);
        let s2 = Snapshot::from_graph(&g2, &h2, true);
        let diff = diff_snapshots(&s1, &s2, &DiffFilter::default());

        let actual: BTreeSet<String> = diff.impacted().into_iter().map(String::from).collect();
        let seed_vec: Vec<usize> = mutated.iter().copied().collect();
        let expected_ids = oracle_reverse_closure(n, &edges, &seed_vec);
        let expected: BTreeSet<String> = expected_ids.into_iter().map(|i| format!("//pkg:t{i}")).collect();

        assert_eq!(
            actual, expected,
            "differential oracle mismatch on seed {seed_idx} (n={n}, edges={})",
            edges.len()
        );
    }
}

/// Permutation invariance: `--order_output=no` emits targets in arbitrary order.
/// Hashing the same graph in 5 shuffled arrival orders must yield bit-for-bit identical hashes.
#[test]
fn permutation_invariance_under_order_output_no() {
    let mut rng = Rng(0x1234_5678_9ABC_DEF0u64);
    let n = 120;
    let mut targets = Vec::with_capacity(n);
    for i in 0..n {
        let mut deps = Vec::new();
        for d in 1..=3 {
            if i >= d {
                deps.push(format!("//p:t{}", i - d));
            }
        }
        targets.push(Target {
            r#type: Some(target_type::RULE),
            rule: Some(Rule {
                name: Some(format!("//p:t{i}")),
                rule_class: Some("go_library".into()),
                rule_input: deps,
                ..Default::default()
            }),
            ..Default::default()
        });
    }

    let hash_order = |ordered: &[Target]| -> Snapshot {
        let mut wire = Vec::new();
        for t in ordered {
            encode_streamed_target(t, &mut wire);
        }
        let mut reader = StreamedProtoReader::new(Cursor::new(wire));
        let g = BuildGraph::from_streamed_proto(&mut reader, None).unwrap();
        let h = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
        Snapshot::from_graph(&g, &h, true)
    };

    let baseline = hash_order(&targets);
    for _ in 0..5 {
        let mut shuffled = targets.clone();
        for i in (1..shuffled.len()).rev() {
            let j = rng.gen_range(i + 1);
            shuffled.swap(i, j);
        }
        let snap = hash_order(&shuffled);
        assert_eq!(baseline.entries, snap.entries);
    }
}

/// BVA: Exact boundary values (0 targets, 1 target, and level widths 63 / 64 / 65
/// across the serial↔Rayon threshold in `compute_graph_hashes`).
#[test]
fn bva_empty_single_and_parallel_threshold_boundaries() {
    for width in [0usize, 1, 63, 64, 65] {
        let g = build_synthetic_graph(width, &[], &BTreeSet::new());
        let h = compute_graph_hashes(&g, &HashConfig::default()).unwrap();
        assert_eq!(h.node_hashes.len(), width);

        let s = Snapshot::from_graph(&g, &h, true);
        let self_diff = diff_snapshots(&s, &s, &DiffFilter::default());
        assert!(self_diff.impacted().is_empty());
    }
}

/// Hostile-input resilience: truncated varints, varint overflow, and corrupt JSON
/// must return clean errors / safe fallbacks without panicking.
#[test]
fn hostile_input_resilience() {
    // Truncated varint
    let mut r1 = StreamedProtoReader::new(Cursor::new(vec![0x80u8]));
    assert!(r1.next_target().is_err());

    // Varint overflow (10 continuation bytes)
    let mut r2 = StreamedProtoReader::new(Cursor::new(vec![0x80u8; 12]));
    assert!(r2.next_target().is_err());

    // Corrupt MODULE.bazel.lock JSON -> safe empty digests, no panic
    let d = BzlmodDigests::from_lockfile_bytes(b"{not valid json!!!");
    assert!(d.repo_digests.is_empty());
}

/// TDD: Multi-configuration cquery targets (e.g. same label `//pkg:lib` built under both
/// `target` and `exec` configurations). Mutating the FIRST configuration must NOT be
/// overwritten/hidden by the SECOND configuration.
#[test]
fn cquery_multi_configuration_preserves_both_configs() {
    use bazel_delta::proto::{
        Configuration, ConfiguredRuleInput, ConfiguredTarget, CqueryResult, StreamedCqueryReader,
    };
    use prost::Message;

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

    let w1 = build_cquery_wire("//pkg:exec_dep_v1");
    let w2 = build_cquery_wire("//pkg:exec_dep_v2");

    let mut r1 = StreamedCqueryReader::new(Cursor::new(w1));
    let mut r2 = StreamedCqueryReader::new(Cursor::new(w2));
    let g1 = BuildGraph::from_streamed_cquery(&mut r1, None).unwrap();
    let g2 = BuildGraph::from_streamed_cquery(&mut r2, None).unwrap();

    let h1 = compute_graph_hashes(&g1, &HashConfig::default()).unwrap();
    let h2 = compute_graph_hashes(&g2, &HashConfig::default()).unwrap();
    let s1 = Snapshot::from_graph(&g1, &h1, true);
    let s2 = Snapshot::from_graph(&g2, &h2, true);
    let diff = diff_snapshots(&s1, &s2, &DiffFilter::default());
    assert_eq!(
        diff.impacted(),
        vec!["//pkg:lib"],
        "changing the first (exec) config must not be overwritten by the second (target) config"
    );
}

/// TDD: Diffing two `MODULE.bazel.lock` files returns the exact set of changed external repos.
#[test]
fn bzlmod_diff_identifies_exact_changed_repos() {
    let lock1 = r#"{
        "moduleExtensions": {
            "@@gazelle+//:extensions.bzl%go_deps": {
                "general": {
                    "generatedRepoSpecs": {
                        "com_github_stretchr_testify": { "attributes": { "sha256": "111" } },
                        "org_golang_x_sys": { "attributes": { "sha256": "222" } }
                    }
                }
            }
        }
    }"#;
    let lock2 = lock1.replace("111", "999");
    let d1 = BzlmodDigests::from_lockfile_bytes(lock1.as_bytes());
    let d2 = BzlmodDigests::from_lockfile_bytes(lock2.as_bytes());
    assert_eq!(d1.diff_changed_repos(&d2), vec!["com_github_stretchr_testify"]);
}

/// Adversarial test: regex metacharacters (`.` and `+`) in Bzlmod repo names must be escaped
/// in the `rdeps(..., filter(...))` pushdown expression.
#[test]
fn pushdown_query_escapes_regex_metacharacters() {
    use bazel_delta::bzlmod::build_external_pushdown_query;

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
