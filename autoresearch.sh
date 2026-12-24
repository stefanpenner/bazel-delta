#!/usr/bin/env bash
set -euo pipefail

# Benchmark script for pi-autoresearch emitting structured METRIC lines.
# Progress and errors go to stderr. A failed step or an unreadable number fails the script,
# so a METRIC line always holds a measured value.
SC_RS="${BAZEL_DELTA_BENCH_REPO:-/Users/stef/src/stefanpenner/sc-rs}"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

run() { # run <log> <command...>: show the log only when the command fails
  local log="$TMP/$1" rc=0
  shift
  "$@" >"$log" 2>&1 || rc=$?
  if ((rc != 0)); then
    tail -n 40 "$log" >&2
    echo "autoresearch: exit $rc from: $*" >&2
    exit "$rc"
  fi
}

need() { # need <name> <value>
  [[ "$2" =~ ^[0-9]+(\.[0-9]+)?$ ]] || { echo "autoresearch: no value for $1" >&2; exit 1; }
  echo "METRIC $1=$2"
}

# median <bench> <ns per output unit>: Criterion picks the unit, so convert it here
median() {
  grep -A2 "$1" "$TMP/bench" | awk -v out="$2" '
    BEGIN { ns["ns"] = 1; ns["µs"] = 1e3; ns["us"] = 1e3; ns["ms"] = 1e6; ns["s"] = 1e9 }
    /time:/ { sub(/.*\[/, ""); if ($4 in ns) printf "%.4f", $3 * ns[$4] / out; exit }'
}

field() { grep -Eo "$1=[0-9]+" "$TMP/warm" | head -n1 | cut -d= -f2; }

# Color codes would split `elapsed_ms=` in the log.
export CARGO_BUILD_RUSTC_WRAPPER="" STARLIFT_ALLOW_ROOT_BAZEL=1 NO_COLOR=1
run build cargo build --release --bin bazel-delta
BIN="$(cargo metadata --no-deps --format-version 1 | sed -E 's/.*"target_directory":"([^"]+)".*/\1/')/release/bazel-delta"

# 1. Criterion 50k-target Merkle-DAG hash & diff
run bench cargo bench --bench graph_bench -- --sample-size 15

# 2. Real Bazel 9 Bzlmod repo (sc-rs): the first run primes the stat cache, the second is measured
SNAP="$TMP/snap.bdlt"
GEN=(generate-hashes "$SNAP" -w "$SC_RS" -q '//crates/...:*' --cache "$TMP/stat.cache")
run prime "$BIN" "${GEN[@]}"
run warm "$BIN" -v "${GEN[@]}"

need merkle_hash_50k_ms "$(median merkle_hash_50k_targets 1e6 || true)"
need diff_50k_us "$(median diff_snapshots_50k_targets 1e3 || true)"
need sc_rs_warm_total_ms "$(field elapsed_ms || true)"
need sc_rs_files_cached "$(field files_cached || true)"
need sc_rs_snap_bytes "$(wc -c <"$SNAP" | tr -d ' ')"
