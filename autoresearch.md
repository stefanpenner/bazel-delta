# bazel-delta pi-autoresearch Campaign

## Primary Metric
- `METRIC merkle_hash_50k_ms` (lower is better)
- Secondary: `diff_50k_us`, `sc_rs_warm_total_ms`, `sc_rs_files_cached`, `sc_rs_snap_bytes`

## Correctness Gate (`./autoresearch.checks.sh`)
- `RUSTFLAGS="-D warnings" cargo build --release --bin bazel-delta`
- `cargo test` (unit + cycle-safety + real Bazel 9 `query` + real Bazel 9 `cquery` platform `select()` E2E)
- `tlc spec/MerkleDag.tla`
- `lean spec/MerkleDag.lean`

## Experiment Log
| # | Hypothesis | `merkle_hash_50k_ms` | `diff_50k_us` | Status |
|---|---|---|---|---|
| 0 | Baseline (parallel per-level Rayon + per-node `Vec` allocs) | 21.31 ms | 312.2 µs | baseline |
| 1 | Adaptive serial/parallel threshold (<64 SCCs) + reusable scratch `Vec` | 16.19 ms (-31.6%) | 309.7 µs | KEEP |
| 2 | `(mtime, size, ino)` stat cache + parallel chunked `streamed_proto` decode + CSR `rdeps` | 16.32 ms (7.76 ms wide) | 306.6 µs | KEEP |
| 3 | Single-arena `StringInterner` + Kahn fast-path `topological_dag_levels` (zero SCC Vec allocs) | 13.82 ms (-15.3%) / 3.35 ms wide (-59.3%) | 310.2 µs | KEEP |
| 4 | Stack small-fanout sort (`deps <= 8`) + `collect_into_vec(&mut updates)` buffer reuse | **13.66 ms / 2.97 ms wide (-6.8%)** | **307.1 µs** | KEEP |
