use criterion::{Criterion, black_box, criterion_group, criterion_main};

use bazel_delta::graph::BuildGraph;
use bazel_delta::hasher::{HashConfig, compute_graph_hashes};
use bazel_delta::proto::{Rule, Target, target_type};
use bazel_delta::snapshot::{DiffFilter, Snapshot, diff_snapshots};

fn synthetic_graph(num_targets: usize, fanout: usize) -> BuildGraph {
    let mut g = BuildGraph::with_capacity(num_targets);
    for i in 0..num_targets {
        let mut deps = Vec::with_capacity(fanout);
        for d in 1..=fanout {
            if i >= d {
                deps.push(format!("//pkg_{}:t_{}", (i - d) / 100, i - d));
            }
        }
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(format!("//pkg_{}:t_{}", i / 100, i)),
                    rule_class: Some("rust_library".to_string()),
                    rule_input: deps,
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

fn synthetic_wide_graph(num_targets: usize, num_layers: usize, fanout: usize) -> BuildGraph {
    let mut g = BuildGraph::with_capacity(num_targets);
    let per_layer = (num_targets / num_layers).max(1);
    for i in 0..num_targets {
        let layer = i / per_layer;
        let mut deps = Vec::with_capacity(fanout);
        if layer > 0 {
            let prev_start = (layer - 1) * per_layer;
            for d in 0..fanout {
                let target_idx = prev_start + ((i + d * 7) % per_layer);
                deps.push(format!("//pkg_{}:t_{}", target_idx / 100, target_idx));
            }
        }
        g.ingest_target(
            Target {
                r#type: Some(target_type::RULE),
                rule: Some(Rule {
                    name: Some(format!("//pkg_{}:t_{}", i / 100, i)),
                    rule_class: Some("rust_library".to_string()),
                    rule_input: deps,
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

fn bench_merkle_hash_and_diff(c: &mut Criterion) {
    let graph = synthetic_graph(50_000, 4);
    let wide_graph = synthetic_wide_graph(50_000, 10, 4);
    let cfg = HashConfig::default();

    c.bench_function("merkle_hash_50k_targets", |b| {
        b.iter(|| {
            let h = compute_graph_hashes(black_box(&graph), black_box(&cfg)).unwrap();
            black_box(h.node_hashes.len())
        })
    });

    c.bench_function("merkle_hash_50k_wide_monorepo", |b| {
        b.iter(|| {
            let h = compute_graph_hashes(black_box(&wide_graph), black_box(&cfg)).unwrap();
            black_box(h.node_hashes.len())
        })
    });

    let h1 = compute_graph_hashes(&graph, &cfg).unwrap();
    let s1 = Snapshot::from_graph(&graph, &h1, true);
    let mut s2 = s1.clone();
    s2.entries[25_000].hash[0] ^= 0xff;
    let filter = DiffFilter::default();

    c.bench_function("diff_snapshots_50k_targets", |b| {
        b.iter(|| {
            let d = diff_snapshots(black_box(&s1), black_box(&s2), black_box(&filter));
            black_box(d.modified.len())
        })
    });
}

criterion_group!(benches, bench_merkle_hash_and_diff);
criterion_main!(benches);
