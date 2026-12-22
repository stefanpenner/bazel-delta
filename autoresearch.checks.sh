#!/usr/bin/env bash
set -euo pipefail

# Correctness gate for pi-autoresearch & pre-commit verification:
# EVERY kept commit must pass all gates.
# Pass `--no-bazel` or set `SKIP_BAZEL_TEST=1` to skip the Bazel check when
# running in an environment where recursive Bazel is not desired.
SKIP_BAZEL="${SKIP_BAZEL_TEST:-0}"
for arg in "$@"; do
    case "$arg" in
        --no-bazel) SKIP_BAZEL=1 ;;
        *)
            echo "Unknown option: $arg" >&2
            exit 2
            ;;
    esac
done

git diff --check
CARGO_BUILD_RUSTC_WRAPPER="" RUSTFLAGS="-D warnings" cargo build --release --bin bazel-delta
CARGO_BUILD_RUSTC_WRAPPER="" RUSTFLAGS="-D warnings" cargo test --all-targets
tlc spec/MerkleDag.tla
tlc spec/InvertedActionCache.tla
lean spec/MerkleDag.lean
if [ "$SKIP_BAZEL" != "1" ] && [ -z "${TEST_WORKSPACE:-}" ]; then
    bazel test //...
fi
echo "CHECKS_PASS"
