#!/usr/bin/env bash
set -euo pipefail

# Correctness gate for pi-autoresearch: EVERY kept commit must pass all gates.
CARGO_BUILD_RUSTC_WRAPPER="" RUSTFLAGS="-D warnings" cargo build --release --bin bazel-delta
RUSTFLAGS="-D warnings" cargo test
tlc spec/MerkleDag.tla
tlc spec/InvertedActionCache.tla
lean spec/MerkleDag.lean
echo "CHECKS_PASS"
