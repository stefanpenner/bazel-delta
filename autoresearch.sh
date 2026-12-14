#!/usr/bin/env bash
set -euo pipefail

# Benchmark script for pi-autoresearch emitting structured METRIC lines.
CARGO_BUILD_RUSTC_WRAPPER="" cargo build --release --bin bazel-delta >/dev/null 2>&1
BIN="/Users/stef/.cache/cargo-target/release/bazel-delta"

# 1. Criterion 50k-target Merkle-DAG hash & diff
BENCH_OUT=$(CARGO_BUILD_RUSTC_WRAPPER="" cargo bench --bench graph_bench -- --sample-size 15 2>&1)
MERKLE_MS=$(echo "$BENCH_OUT" | grep -A2 "merkle_hash_50k_targets" | grep "time:" | sed -E 's/.*\[[0-9.]+ [a-zµ]+ ([0-9.]+) ms.*/\1/' | head -n1 || true)
DIFF_US=$(echo "$BENCH_OUT" | grep -A2 "diff_snapshots_50k_targets" | grep "time:" | sed -E 's/.*\[[0-9.]+ [a-zµ]+ ([0-9.]+) µs.*/\1/' | head -n1 || true)

# 2. Real Bazel 9 Bzlmod repo (sc-rs) with warm stat cache
CACHE="/tmp/bazel-delta-sc-rs.cache"
SNAP="/tmp/bazel-delta-sc-rs.bdlt"
# Prime cache once
STARLIFT_ALLOW_ROOT_BAZEL=1 "$BIN" generate-hashes "$SNAP" -w /Users/stef/src/stefanpenner/sc-rs -q '//crates/...:*' --cache "$CACHE" >/dev/null 2>&1
# Measure warm run
SC_OUT=$(STARLIFT_ALLOW_ROOT_BAZEL=1 "$BIN" -v generate-hashes "$SNAP" -w /Users/stef/src/stefanpenner/sc-rs -q '//crates/...:*' --cache "$CACHE" 2>&1)
SC_TOTAL_MS=$(echo "$SC_OUT" | grep "elapsed_ms=" | sed -E 's/.*elapsed_ms=([0-9]+).*/\1/' | head -n1 || true)
SC_CACHED=$(echo "$SC_OUT" | grep "files_cached=" | sed -E 's/.*files_cached=([0-9]+).*/\1/' | head -n1 || true)
SNAP_BYTES=$(stat -f%z "$SNAP")

echo "METRIC merkle_hash_50k_ms=${MERKLE_MS:-0}"
echo "METRIC diff_50k_us=${DIFF_US:-0}"
echo "METRIC sc_rs_warm_total_ms=${SC_TOTAL_MS:-0}"
echo "METRIC sc_rs_files_cached=${SC_CACHED:-0}"
echo "METRIC sc_rs_snap_bytes=${SNAP_BYTES:-0}"
