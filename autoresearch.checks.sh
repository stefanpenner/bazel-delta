#!/usr/bin/env bash
set -euo pipefail

# Correctness gate for pi-autoresearch: EVERY kept commit must pass all 4 gates.
CARGO_BUILD_RUSTC_WRAPPER="" RUSTFLAGS="-D warnings" cargo build --release --bin bazel-delta
cargo test
tlc spec/MerkleDag.tla
lean spec/MerkleDag.lean
echo "CHECKS_PASS"
