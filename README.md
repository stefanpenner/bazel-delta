<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.jpg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.jpg" />
  <img src="assets/logo-dark.jpg" alt="bazel-delta" width="100%" />
</picture>

# bazel-delta

`bazel-delta` lists Bazel 8 and 9 rules affected by Git changes. It follows reverse dependencies in the current workspace and can also compare target hashes against a saved snapshot.

## Quick Start

Run from the Bazel workspace root with Git, Bazel and `bazel-delta` on `PATH`.

```bash
# Local edits, staged and unstaged. Git omits untracked files.
bazel-delta diff --base HEAD

# GitHub Actions pull request. Fetch the base branch before running.
bazel-delta diff --gha --rule-class '*_test'
```

`--gha` defaults to `origin/$GITHUB_BASE_REF..HEAD`. Explicit `--base` and `--head` override those refs. Bazel always queries the checkout, so keep it at the intended head.

`diff` prints one rule label per line, sorted and deduplicated. Use `--include-manual` to include rules tagged `manual`, or `--json` for changed files, changed external repositories and impacted targets.

### Snapshot mode

Save a baseline before editing, then reuse it while `HEAD` stays at the same commit.

```bash
key=$(bazel-delta cache-key --ref "$(git rev-parse HEAD)")
bazel-delta generate-hashes "/tmp/$key.bdlt" --no-default-seeds

# After editing tracked files
bazel-delta diff --base HEAD --base-snapshot "/tmp/$key.bdlt"
```

`--no-default-seeds` matches how `diff` hashes the current graph. Keep the query and configuration consistent. `--base-snapshot` accepts a path or HTTP(S) URL. If loading fails, `diff` continues with Git alone.

In CI, use the **base commit SHA** for both cache writes and reads. `cache-key --gha` uses `GITHUB_SHA`, which can identify the PR merge commit. `cache-key` only prints a key.

### Merge Queue & Snapshot Chaining

For `git-mq`, pass `--git-mq` to auto-wire `--base`, `--head`, `--base-snapshot`, and `--write-head-snapshot` from `MQ_BASE_SHA`, `MQ_HEAD_SHA`, and `MQ_BASE_LOCAL_BLOB_DIR`/`MQ_HEAD_LOCAL_BLOB_DIR` (falling back to `MQ_LOCAL_BLOB_DIR/<sha>/bazel-delta.bdlt` or `MQ_SNAPSHOT_DIR/<sha>.bdlt`):

```bash
bazel-delta diff --git-mq --target-pattern-file .mq/targets.txt --full-if MODULE.bazel --full-if .bazelrc && bazel test --target_pattern_file=.mq/targets.txt
```

Explicit `--base`, `--head`, `--base-snapshot`, and `--write-head-snapshot` flags override the `--git-mq` defaults, and missing base snapshots fall back cleanly to Git-based diffing.

For other merge queues that land commits sequentially, you can also pass the snapshot flags explicitly:

```bash
bazel-delta diff \
  --base "$BASE_SHA" --head HEAD \
  --base-snapshot ".mq/snapshots/$BASE_SHA.bdlt" \
  --write-head-snapshot ".mq/snapshots/$HEAD_SHA.bdlt" \
  --target-pattern-file ".mq/targets.txt" \
  --full-if MODULE.bazel --full-if .bazelrc --full-if 'rbe/**' \
  --json

bazel test --target_pattern_file=.mq/targets.txt
```

- `--write-head-snapshot <path>` atomically writes the new `.bdlt` snapshot (sibling temp file + rename) from the same single Bazel query that `diff` already runs.
- `--target-pattern-file <path>` writes the sorted, deduplicated affected target labels (one per line) for `bazel test --target_pattern_file=<path>`, avoiding shell `ARG_MAX` limits.
- `--full-if <glob>` (repeatable, supports `*`, `?`, `**`) emits `//...` and sets `"full_rebuild": true` in `--json` output whenever any changed file matches.

## Why This Exists

- **One checkout.** One Bazel invocation supplies the graph for Git changes and the optional snapshot comparison.
- **Selective dependency updates.** A lockfile edit can affect one external repository. Per-repository digests let `diff` follow its consumers.
- **Changes beyond file paths.** Snapshot hashes capture rule attributes and transitive inputs that a changed-file list can miss.

## The Invalidation Tree

`diff` chooses the query first, then selects rules from the returned graph.

```text
1. Compare MODULE.bazel.lock registry hashes and generated repo specs.
   With the default query (//...:*), count added, changed or removed repos.
   ├─ 0       No digest changes detected → keep the original query.
   ├─ 1–200   Trace matching repos in Bazel → add their reverse dependencies
   │          to //...:* (//... with --cquery).
   └─ >200    Avoid a large regex and command line → query deps(//...).
   A custom query passes through unchanged.

2. Did .bazelversion, .bazelrc or MODULE.bazel change at the root?
   ├─ Yes  Build settings or module resolution can change → select every rule.
   └─ No   Combine these starting points and follow reverse dependencies.
           ├─ Source path in the graph → rules that consume the file.
           ├─ BUILD or BUILD.bazel → every rule in that package, since
           │  rule attributes can change without a source dependency edge.
           └─ Matching external nodes → direct and transitive consumers.

3. Did a base snapshot load?
   ├─ Yes  Compare target hashes → add new and modified rules.
   └─ No   Keep the Git result.
```

Rule-class and tag filters apply to both results. Removed labels are absent from `diff` output.

## Measured Performance

Apple Silicon, Bazel 9.3.3. The first three rows measure in-memory operations on synthetic graphs. The last two include Bazel.

| Workload | Time | Throughput or snapshot size |
|---|---:|---|
| Hash 50k targets, 10 layers × 5k | 7.76 ms | ~6.44M targets/sec (~155 ms / 1M targets, extrapolated) |
| Hash 50k targets, deep chain | 16.32 ms | ~3.06M targets/sec |
| Diff 50k targets, one changed hash | 307 µs | ~163M targets/sec |
| Rust Bzlmod (`sc-rs`, 2,601 targets, 1,980 files) | 456 ms (42 ms Rust) | 12.4 KB zstd-compressed `BDLT`, <1 ms diff |
| Go Bzlmod (`buildtools`, warm 1-file edit) | 69 ms (2.1 ms Rust) | 8.1 KB `BDLT`, 1 hashed / 326 cached |

### Comparison: Apples-to-Apples vs Optimal Mode

`bazel-delta` numbers are measured (Apple Silicon, Bazel 9.3.3, `buildtools` warm 1-file PR edit) and reproducible via [benches/graph_bench.rs](benches/graph_bench.rs), [autoresearch.sh](autoresearch.sh), and [autoresearch.checks.sh](autoresearch.checks.sh); `bazel-diff` and `target-determinator` show typical architectural ranges for the same workloads.

| Mode / Comparison | Tool | Bazel Calls / PR | Cold PR (`buildtools`) | Warm PR (`buildtools`) | Peak RAM @ 1M Targets | Snapshot Size (`sc-rs`) |
|---|---|---:|---:|---:|---:|---:|
| **Apples-to-apples (`query`)** | `bazel-diff` (JVM) | 2× `query` | ~5–12 s | ~2–5 s | 4–12 GB | ~180 KB (JSON) |
| **Apples-to-apples (`query`)** | `bazel-delta` (`query`) | 1× `query` | **1,770 ms** (9.0 ms Rust) | **85 ms** (2.3 ms Rust) | ~150–250 MB | **12.4 KB** (`BDLT`) |
| **Apples-to-apples (`cquery`)** | `target-determinator` (Go) | 2× `cquery` + 2× checkout | ~15–25 s | ~1.5–3 s | 1–3 GB | N/A |
| **Apples-to-apples (`cquery`)** | `bazel-delta` (`--cquery`) | 1× `cquery` | **~9.8 s** (1.0 ms Rust) | ~200–400 ms | ~150–250 MB | **12.4 KB** (`BDLT`) |
| **Optimal mode** | **`bazel-delta diff` + `--cache` + `--base-snapshot`** | **1× adaptive** | **1,088–1,770 ms** | **69 ms** (2.1 ms Rust) | **~150–250 MB** | **12.4 KB** (`BDLT`) |

> **Formats:** **`BDLT`** (**B**azel **D**e**LT**a, [src/snapshot.rs](src/snapshot.rs)) is the zstd-compressed, label-sorted binary target-hash snapshot format (`O(N + M)` merge diff). **`BDLC`** ([src/cache.rs](src/cache.rs)) is the persistent `(mtime, size, ino, exec)` BLAKE3 file stat cache format.

## Soundness Boundaries & Built-in Mitigations

`bazel-delta` gives you a built-in, opt-in mitigation for each boundary without slowing down normal PRs:

| Boundary | Built-in `bazel-delta` Mitigation |
|---|---|
| **`.bzl` edits, deleted inputs, imported `.bazelrc` files** | Pass `--base-snapshot <path-or-url>` to `diff` (or use `generate-hashes` + `get-impacted-targets`). Snapshot mode automatically follows `.bazelrc` `import`/`try-import` (`discover_default_seeds`), hashes `.bzl` `subinclude` edges, and diffs full Merkle-DAGs. Add extra global config files via `--seed-filepaths=...`. |
| **Reproducible extensions or `local_path_override`** | Pass `-q 'deps(//...)'` + `--cache stat.bdlc` so Bazel emits external `SourceFile` paths on disk and `bazel-delta` BLAKE3-hashes them in parallel (serving unchanged files from the `BDLC` stat cache). |
| **Multi-platform / `select()` / transitions** | Pass `--cquery --platforms=<label>` per CI platform leg (e.g. `--platforms=//:linux_x86_64`). Resolves active `select()` branches, mixes `Configuration.checksum`, and XOR-merges multi-config (`exec` + `target`) appearances. |

## Verification & Reproducible Benchmarks

```bash
# Release build with warnings denied, Rust tests, TLC and Lean 4
./autoresearch.checks.sh

# Reproduce the three synthetic workloads with Criterion
cargo bench --bench graph_bench -- --sample-size 20

# Optimized Bazel build
bazel build --config=release //:bazel-delta
```

## Prior Art & Credits

- [bazel-diff](https://github.com/Tinder/bazel-diff) inspired the separate target-hash generation and snapshot comparison steps.
- [target-determinator](https://github.com/bazel-contrib/target-determinator) informed configured target selection with `cquery`.
- Git's `DIRC` index format and LevelDB/RocksDB SSTables inspired the sorted, stat-keyed `BDLT` / `BDLC` binary formats.
