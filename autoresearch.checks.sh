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

START_TS="$(date +%s)"
CURRENT_GATE="init"
CURRENT_CMD=""

emit_summary() {
    local rc=$?
    local elapsed=$(( $(date +%s) - START_TS ))
    if [ "$rc" -eq 0 ]; then
        printf '{"status":"pass","failing_gate":null,"repro_cmd":null,"elapsed_s":%d}\n' "$elapsed"
    else
        printf '{"status":"fail","failing_gate":"%s","repro_cmd":"%s","elapsed_s":%d}\n' \
            "$CURRENT_GATE" "$CURRENT_CMD" "$elapsed" >&2
    fi
}
trap emit_summary EXIT

run_gate() {
    CURRENT_GATE="$1"
    CURRENT_CMD="$2"
    shift 2
    "$@"
}

run_gate "git_diff_check" "git diff --check" git diff --check
run_gate "cargo_build_release" "CARGO_BUILD_RUSTC_WRAPPER='' RUSTFLAGS='-D warnings' cargo build --release --bin bazel-delta" \
    env CARGO_BUILD_RUSTC_WRAPPER="" RUSTFLAGS="-D warnings" cargo build --release --bin bazel-delta
run_gate "cargo_test_all" "CARGO_BUILD_RUSTC_WRAPPER='' RUSTFLAGS='-D warnings' cargo test --all-targets" \
    env CARGO_BUILD_RUSTC_WRAPPER="" RUSTFLAGS="-D warnings" cargo test --all-targets
run_gate "tlc_merkle_dag" "tlc spec/MerkleDag.tla" tlc spec/MerkleDag.tla
run_gate "tlc_inverted_action_cache" "tlc spec/InvertedActionCache.tla" tlc spec/InvertedActionCache.tla
run_gate "lean_merkle_dag" "lean spec/MerkleDag.lean" lean spec/MerkleDag.lean
if [ "$SKIP_BAZEL" != "1" ] && [ -z "${TEST_WORKSPACE:-}" ]; then
    run_gate "bazel_test" "bazel test //..." bazel test //...
fi
echo "CHECKS_PASS"
