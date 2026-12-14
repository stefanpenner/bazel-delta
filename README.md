<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.jpg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.jpg" />
  <img src="assets/logo-dark.jpg" alt="bazel-delta" width="100%" />
</picture>

# bazel-delta

Fast, formally verified target determinator for Bazel 8 & 9 in Rust. Computes affected rules from a single Bazel invocation using Git diffs, per-repo `MODULE.bazel.lock` digests, and optional `BDLT` target-hash snapshots.

## Quick Start

```bash
# Local edits against HEAD (excludes `manual` targets by default)
bazel-delta diff --base HEAD | xargs bazel test --build_tests_only=false

# GitHub Actions PR (auto-infers origin/$GITHUB_BASE_REF..HEAD)
bazel-delta diff --gha --cquery --platforms=//:linux_x86_64

# Merge queue / snapshot chaining (git-mq auto-wires base/head/snapshots)
bazel-delta diff --git-mq --target-pattern-file .mq/targets.txt --full-if MODULE.bazel --full-if .bazelrc
bazel test --target_pattern_file=.mq/targets.txt
```

- Pass `--base-snapshot <path-or-url>` to load a base snapshot concurrently while Bazel runs (falls back to Git alone on miss).
- Pass `--write-head-snapshot <path>` to atomically save the new snapshot from the same query.
- Pass `--include-manual` to include `manual` targets, or `--json` for structured output.
- See [examples/ci-github-actions.yml](examples/ci-github-actions.yml) for a complete CI workflow.

## Why This Exists

- **One Bazel call, one checkout:** No second `git checkout` or second `cquery` per PR.
- **Granular Bzlmod eviction:** Diffs `MODULE.bazel.lock` per external repo (~2 ms) instead of invalidating the entire workspace or walking `output_base/external/`.
- **Both modes in one binary:** Unconfigured `query` (3–5× faster in Bazel) and platform-aware `--cquery` (`select()` + multi-config transitions).
- **Supermassive-repo footprint:** Interned `u32` graph, CSR `rdeps`, parallel chunked `streamed_proto` decode, BLAKE3 + `BDLC` stat cache.

## Invalidation Tree

```text
1. MODULE.bazel.lock diff (git show BASEREF..HEAD — ~2 ms)
   ├─ 0 changed repos      → //...:* (no external traversal)
   ├─ 1–200 changed repos  → //...:* + rdeps(//..., filter(<repos>, deps(//...)))
   └─ >200 changed repos   → deps(//...) (avoids Java regex / argv cliff)

2. Root .bazelversion, .bazelrc, MODULE.bazel, or --full-if glob matched?
   ├─ Yes → select all rules (//...)
   └─ No  → CSR rdeps from changed files, edited BUILD packages, and changed external repos

3. --base-snapshot loaded?
   ├─ Yes → union with O(N+M) Merkle-DAG snapshot diff
   └─ No  → emit Git + Skyframe result
```

## Performance

Measured on Apple Silicon (Bazel 9.3.3); reproducible via [benches/graph_bench.rs](benches/graph_bench.rs), [autoresearch.sh](autoresearch.sh), and [autoresearch.checks.sh](autoresearch.checks.sh). `bazel-diff` and `target-determinator` columns show typical ranges.

| Mode | Tool | Bazel Calls | Cold (`buildtools`) | Warm (`buildtools`) | RAM @ 1M | Snapshot (`sc-rs`) |
|---|---|---:|---:|---:|---:|---:|
| `query` | `bazel-diff` (JVM) | 2× | ~5–12 s | ~2–5 s | 4–12 GB | ~180 KB (JSON) |
| `query` | `bazel-delta` | 1× | **1,770 ms** (9 ms Rust) | **85 ms** (2.3 ms Rust) | ~150–250 MB | **12.4 KB** (`BDLT`) |
| `cquery` | `target-determinator` (Go) | 2× + 2× checkout | ~15–25 s | ~1.5–3 s | 1–3 GB | — |
| `cquery` | `bazel-delta --cquery` | 1× | **~9.8 s** (1 ms Rust) | ~200–400 ms | ~150–250 MB | **12.4 KB** (`BDLT`) |
| Optimal | **`bazel-delta diff` + cache** | **1× adaptive** | **1,088–1,770 ms** | **69 ms** (2.1 ms Rust) | **~150–250 MB** | **12.4 KB** (`BDLT`) |

In-memory synthetic 50k-target Criterion benchmarks: **2.97 ms** wide monorepo (~16.8M targets/s, ~59 ms / 1M targets), **13.66 ms** deep serial chain (~3.66M targets/s), **307 µs** snapshot diff (~163M targets/s). Real Rust Bzlmod (`sc-rs`, 2,601 targets, 1,980 files): **456 ms** total (42 ms Rust).

> **Formats:** **`BDLT`** ([src/snapshot.rs](src/snapshot.rs)) is a zstd-compressed, label-sorted binary snapshot (`O(N+M)` merge diff). **`BDLC`** ([src/cache.rs](src/cache.rs)) is a persistent `(mtime, size, ino, exec)` BLAKE3 file stat cache.

## Soundness Boundaries & Mitigations

| Boundary | Built-in Mitigation |
|---|---|
| **`.bzl` edits, deleted inputs, imported `.bazelrc`** | Pass `--base-snapshot` (or `generate-hashes` + `get-impacted-targets`), which follows `.bazelrc` imports and hashes `.bzl` `subinclude` edges; add custom triggers via `--full-if` / `--seed-filepaths`. |
| **Reproducible extensions / `local_path_override`** | Pass `-q 'deps(//...)' --cache stat.bdlc` to BLAKE3-hash external files on disk with stat caching. |
| **Multi-platform / `select()` / transitions** | Pass `--cquery --platforms=<label>` per CI platform leg (XOR-merges multi-config targets). |

## Build & Verify

```bash
./autoresearch.checks.sh                          # -D warnings, 29 tests, TLA+ (tlc), Lean 4 (lean)
cargo bench --bench graph_bench -- --sample-size 20
bazel build --config=release //:bazel-delta       # Hermetic Bazel 9 build (Linux/macOS/Windows)
```

## Prior Art & Credits

- [bazel-diff](https://github.com/Tinder/bazel-diff) — decoupled target-hash snapshots and Merkle-DAG diffing.
- [target-determinator](https://github.com/bazel-contrib/target-determinator) — `cquery`-based configured target selection and Bazel edge-case rigor.
- Git `DIRC` index & LevelDB/RocksDB SSTables — sorted, stat-keyed `BDLT` / `BDLC` binary formats.
