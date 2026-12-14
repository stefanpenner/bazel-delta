# bazel-delta

A fast, formally verified Bazel 8 & 9 target determinator and `bazel-diff` alternative written in Rust for supermassive repositories.

## Quick Start

```bash
# Local dev: diff working tree against HEAD (excludes `manual` targets by default)
bazel-delta diff --base HEAD | xargs bazel test --build_tests_only=false

# GitHub Actions PR: auto-infers base/head from GHA env vars, platform-aware cquery
bazel-delta diff --gha --cquery --platforms=//:linux_x86_64

# Snapshot mode (publish on main with auto-upload, restore concurrently on PRs)
KEY=$(bazel-delta cache-key --gha --platform //:linux_x86_64)
bazel-delta generate-hashes "${KEY}.bdlt" --cquery --platforms=//:linux_x86_64 --cache stat.bdlc
bazel-delta diff --gha --cquery --platforms=//:linux_x86_64 --base-snapshot "https://cache.example.com/${KEY}.bdlt"
```

Use `--cquery --platforms=...` for multi-platform CI or `select()`-heavy repos; use default `query` for single-platform repos (3–5× faster in Bazel). See [examples/ci-github-actions.yml](examples/ci-github-actions.yml).

## Why This Exists

- **1× Bazel invocation on PRs (no second `git checkout`):** Decoupled `BDLT` snapshots and git-aware `diff` cut CI wall time in half compared to two-revision checkout tools.
- **Granular Bzlmod (`MODULE.bazel.lock`) eviction:** Diffs `MODULE.bazel.lock` per external repo (~2 ms) instead of nuking the entire monorepo or walking `output_base/external/`.
- **Both modes in one static binary:** Fast unconfigured `query` (like `bazel-diff`) and multi-config platform-aware `--cquery` (like `target-determinator`).
- **Built for supermassive repos:** Native Rust, streaming parallel `streamed_proto` decode, BLAKE3 + `(mtime, size, ino, exec)` stat cache, interned `u32` graph + CSR `rdeps` (~150–250 MB RSS at 1M targets).
- **Formally verified:** Machine-checked TLA+ (`spec/MerkleDag.tla`) and Lean 4 (`spec/MerkleDag.lean`) proofs + 100-seed differential oracle tests.

## The Invalidation Tree (Why & Impact)

```text
PR (shallow git clone: BASEREF..HEAD)
├── 1. Global seed changed (.bazelversion / .bazelrc / imported rc / MODULE.bazel)?
│     └── YES → Invalidate all targets in universe (fail-closed baseline)
│
├── 2. MODULE.bazel.lock changed? (git show BASEREF vs HEAD — ~2 ms)
│     ├── NO (~95% of PRs) → Main-repo only (//...:* or --cquery //...)
│     │     Impact: 0 output_base/external I/O, 0 external protobufs streamed.
│     └── YES → BzlmodDigests::diff_changed_repos() (~2 ms)
│           ├── 1..=200 changed repos → Pushdown: rdeps(//..., filter(<repos>, deps(//...)))
│           │     Impact: Skyframe traces direct + transitive (@A → @B); untouched repos skipped.
│           └── >200 changed repos → Plain deps(//...)
│                 Impact: avoids Java regex NFA / argv cliff on mega lockfile upgrades.
│
└── 3. Main-repo file & target hashing
      ├── Regular file → (mtime, size, ino, exec) BDLC v2 stat cache → BLAKE3 on miss
      ├── Directory / Symlink → Recursive sorted BLAKE3 / link target + referent bytes
      ├── Rule intrinsic → Sorted, length-prefixed attributes + select() (skips generator_location)
      └── Multi-config cquery → Order-independent XOR hash + union of resolved select() deps
```

## Measured Performance (Apple Silicon, Bazel 9.3.3)

| Workload | Time | Throughput / Size |
|---|---:|---|
| **50k-target wide monorepo** (10 layers × 5k) | **7.76 ms** | **~6.44M targets/sec** (~155 ms / 1M targets) |
| **50k-target deep chain** (worst-case serial) | **16.32 ms** | **~3.06M targets/sec** |
| **50k-target snapshot diff** (`O(N + M)` merge) | **307 µs** | **~163M targets/sec** |
| **Real Rust Bzlmod (`sc-rs`, 2,601 targets, 1,980 files)** | **456 ms** (42 ms Rust) | **12.4 KB** `BDLT` zstd, **<1 ms** diff |
| **Real Go Bzlmod (`buildtools`, warm 1-file edit)** | **69 ms** (2.1 ms Rust) | **8.1 KB** `BDLT`, 1 hashed / 326 cached |

## Verification & Reproducible Benchmarks

```bash
# Full gate: -D warnings, 29 unit/E2E/differential/Codex-adversarial tests, TLA+ (tlc), Lean 4 (lean)
./autoresearch.checks.sh

# Criterion 50k-target benchmarks (wide monorepo, deep chain, snapshot diff)
cargo bench --bench graph_bench -- --sample-size 20

# Hermetic Bazel 9 build (Linux / macOS / Windows release workflow in .github/workflows/release.yml)
bazel build --config=release //:bazel-delta
```

## Prior Art & Credits

`bazel-delta` stands on the shoulders of two pioneering projects in the Bazel ecosystem:
- **[bazel-diff](https://github.com/Tinder/bazel-diff)** (Tinder) — pioneered decoupled target-hash snapshots and Merkle-DAG diffing for selective Bazel CI.
- **[target-determinator](https://github.com/bazel-contrib/target-determinator)** (Toolchain / Bazel Contrib) — pioneered `cquery`-based configured target determination and set the bar for subtle Bazel edge cases (`generator_location`, directory inputs, executable permissions, and `select()` resolution).
