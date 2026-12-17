<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.jpg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.jpg" />
  <img src="assets/logo-dark.jpg" alt="bazel-delta" width="100%" />
</picture>

# bazel-delta

Fast, formally verified target determinator for Bazel 8 & 9 in Rust. Computes affected rules from either a **single Bazel invocation** (Git diffs + `MODULE.bazel.lock` digests + optional `BDLT` snapshots) or **zero Bazel invocations** using a prebuilt **`SKR1`** reverse index.

## Quick Start

```bash
# Local edits against HEAD (excludes `manual` targets by default)
bazel-delta diff --base HEAD | xargs bazel test --build_tests_only=false

# GitHub Actions PR (auto-infers origin/$GITHUB_BASE_REF..HEAD)
bazel-delta diff --gha --cquery --platforms=//:linux_x86_64

# Merge queue / snapshot chaining (git-mq auto-wires base/head/snapshots/SKR1)
bazel-delta diff --git-mq --target-pattern-file .mq/targets.txt --full-if MODULE.bazel --full-if .bazelrc
bazel test --target_pattern_file=.mq/targets.txt

# Zero-Bazel mode: index a baseline once, then diff any PR in milliseconds without starting Bazel
bazel-delta index-skr1 --cache-dir .git/mq/cache --branch main
bazel-delta diff --base origin/main --head HEAD --skr1 .git/mq/cache
```

- Pass `--base-snapshot <path-or-url>` to load a base snapshot concurrently while Bazel runs (falls back to Git alone on miss).
- Pass `--write-head-snapshot <path>` to atomically save the new snapshot from the same query.
- Pass `--skr1 <file-or-cache-dir>` to resolve affected targets directly from an `SKR1` reverse index with **0 Bazel calls** (falls back cleanly to Bazel on miss or structural drift).
- Pass `--include-manual` to include `manual` targets, or `--json` for structured output.
- See [examples/ci-github-actions.yml](examples/ci-github-actions.yml) for a complete CI workflow.

## Zero-Bazel Mode (`SKR1` Reverse Index)

### How It Works

Bazel tracks build dependencies forward:

```text
target -> action -> DepSetOfFiles -> input file
```

`SKR1` flips that graph backwards once at a baseline commit and saves four compact CSR tables to `rdeps.skr1`:

1. **Action graph:** maps each input file through `DepSetOfFiles` and actions to output files and targets (including forwarding edges for `build_test`, `filegroup`, and `alias`).
2. **BUILD & `.bzl` map (`FileDeps`):** maps each `BUILD` and `.bzl` file to the packages and targets that load it.
3. **`glob()` map (`ListingDeps`):** maps each globbed directory to the packages and targets that scan it.
4. **External & header map:** maps each external repository name to dependent targets, and each C/C++ `-I` include root to compiling targets.

When a diff arrives, `bazel-delta` answers it without starting Bazel:

1. Run `git diff --name-status` to classify every path (`Added`, `Modified`, `Deleted`, or `Renamed`).
2. Seed the matching `SKR1` tables for each changed path.
3. Walk backwards (reverse BFS) from seeded files and target outputs until every downstream target is reached.
4. Check `mq-barrier` tags first, then filter out `manual` targets (except members of requested suites).
5. Return the target list, or fall back cleanly to Bazel if a safety guard triggers.

You can build `rdeps.skr1` in two ways:
1. **Standalone:** `bazel-delta index-skr1` (runs `aquery` for transitioned actions and `query` for rule tags).
2. **Inside `SKY5` Local Skycache:** Bazel writes `rdeps.skr1` directly from Skyframe RAM in ~2–3 s (either during full `SKY5` upload or standalone via `--experimental_local_skycache_rdeps_out`).

### How Each Change Type Is Handled

| Change | What `SKR1` Does | When It Falls Back to Bazel |
|---|---|---|
| **No change** | Skips all tables and returns zero targets. | Never. |
| **Edit a source file or header** | Looks up the path (and TreeArtifact prefixes) in the action graph and runs reverse BFS. Unused headers and inactive `select()` branches match zero actions. | Stale baseline with structural drift or missing declared-input coverage. |
| **Edit a `BUILD` or `.bzl` file** | Looks up the file in `FileDeps`, emits `//<pkg>:all` for every loading package, seeds the file and those packages' targets, and runs reverse BFS. | Unindexed `.bzl` (e.g., repository rules), missing `FileDeps`, or `--include-suite` / `--rule-class` active with wildcards. |
| **Add or remove a source file or header** | Checks `ListingDeps` on the parent and every ancestor directory for `glob()` callers (or emits `//<pkg>:all` if the index has no `ListingDeps`). For C/C++ headers, also hits targets with matching `-I` include roots to catch `#include` shadowing. For removed files, also seeds the action graph. Runs reverse BFS. | `--include-suite` or `--rule-class` active when a `//<pkg>:all` wildcard is emitted. |
| **Add a `BUILD` file** *(new package or split)* | Emits `//<new_pkg>:all`. Finds the nearest existing ancestor package, emits `//<ancestor>:all`, seeds all ancestor targets, and runs reverse BFS (files moved out of the ancestor package). | `--include-suite` or `--rule-class` active with wildcards. |
| **Remove a `BUILD` file** *(deleted package)* | Skips the deleted package wildcard. Seeds the deleted package's old targets from `FileDeps`. Finds the nearest existing ancestor package, emits `//<ancestor>:all`, seeds all ancestor targets, and runs reverse BFS (remaining files move up to the ancestor package). | `--include-suite` or `--rule-class` active with wildcards. |
| **Edit `MODULE.bazel.lock`** | Diffs changed external repos, looks up each repo in Layer 4, seeds `MODULE.bazel.lock` in the action graph, and runs reverse BFS. | Any changed repo has no Layer 4 match, or the lockfile diff cannot isolate exact repos. |
| **Edit a root config file** | `MODULE.bazel`, `.bazelrc`, `.bazelversion`, `REPO.bazel`, `WORKSPACE.bzlmod`, or any `--full-if` match returns a full rebuild immediately. | Never. |
| **Stale baseline (`main` moved)** | Computes `baseline..base` drift. For modify-only drift, widens touched actions to their full declared inputs before running PR BFS. | Any `BUILD`, `.bzl`, `MODULE.bazel.lock`, `Added`, `Deleted`, or `Renamed` drift, or a widened `discovers_inputs` action without `FEAT_DECLARED_OVERLAY`. |

Safety invariants are model-checked in [spec/InvertedActionCache.tla](spec/InvertedActionCache.tla).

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

| Mode | Tool | Bazel Calls | Cold (`buildtools`) | Warm (`buildtools`) | RAM @ 1M | Artifact (`sc-rs`) |
|---|---|---:|---:|---:|---:|---:|
| `query` | `bazel-diff` (JVM) | 2× | ~5–12 s | ~2–5 s | 4–12 GB | ~180 KB (JSON) |
| `query` | `bazel-delta` | 1× | **1,770 ms** (9 ms Rust) | **85 ms** (2.3 ms Rust) | ~150–250 MB | **12.4 KB** (`BDLT`) |
| `cquery` | `target-determinator` (Go) | 2× + 2× checkout | ~15–25 s | ~1.5–3 s | 1–3 GB | — |
| `cquery` | `bazel-delta --cquery` | 1× | **~9.8 s** (1 ms Rust) | ~200–400 ms | ~150–250 MB | **12.4 KB** (`BDLT`) |
| **Reverse index** | **`bazel-delta --skr1`** | **0×** | **~25–230 ms** (batch) | **~1 ms** (lookup) | **~100 MB** | **3–5 MB** (`index-skr1`) / **17 MB** (`SKY5`) |

Real-world 10–12 commit batch validations (0 missed compatible tests):
- **`abseil-cpp` (Java `SKY5` → `SKR1` → Rust `bazel-delta`):** **75 ms** vs **25.9 s** `bazel query` (**345× faster**; 0/258 missed `cc_test`s, and pruned 112 unnecessary `cc_library` recompiles on `.cc` edits).
- **`sc-rs` (Rust Bzlmod + `exec`/`wasm32` transitions):** **25–46 ms** `diff` / **~230 ms** `mq-impact` vs **24–29 s** `bazel query` (**>100× faster**; 0 missed compatible targets).
- **Synthetic 50k-target Criterion benchmarks:** **2.97 ms** wide monorepo (~16.8M targets/s), **13.66 ms** deep serial chain, **307 µs** snapshot diff.

> **Formats:** **`SKR1`** ([src/skr1.rs](src/skr1.rs)) is a CRC32-checked CSR inverted action/analysis index (raw or `.skr1.zst`). **`BDLT`** ([src/snapshot.rs](src/snapshot.rs)) is a zstd-compressed, label-sorted binary snapshot (`O(N+M)` merge diff). **`BDLC`** ([src/cache.rs](src/cache.rs)) is a persistent `(mtime, size, ino, exec)` BLAKE3 file stat cache.

## Soundness Boundaries & Mitigations

| Boundary | Built-in Mitigation |
|---|---|
| **`.bzl` edits, deleted inputs, imported `.bazelrc`** | Use `--skr1` (Layer 2 `FileDeps` + Layer 3 `ListingDeps` emit `//pkg:all` + downstream consumers) or `--base-snapshot` (follows `.bazelrc` imports and hashes `.bzl` `subinclude` edges); add custom triggers via `--full-if` / `--seed-filepaths`. |
| **Reproducible extensions / `local_path_override`** | Pass `-q 'deps(//...)' --cache stat.bdlc` to BLAKE3-hash external files on disk with stat caching. |
| **Multi-platform / `select()` / transitions** | Use `--skr1` per platform/flag config (captures `exec` and transitioned deps automatically) or `--cquery --platforms=<label>` per CI platform leg. |

## Build & Verify

```bash
./autoresearch.checks.sh                          # -D warnings, unit/integration tests, TLA+ (tlc), Lean 4 (lean)
tlc spec/InvertedActionCache.tla                  # Verify SKR1 4-layer soundness + stale-drift widening invariants
cargo bench --bench graph_bench -- --sample-size 20
bazel build --config=release //:bazel-delta       # Hermetic Bazel 9 build (Linux/macOS/Windows)
```

## Prior Art & Credits

- [bazel-diff](https://github.com/Tinder/bazel-diff) — decoupled target-hash snapshots and Merkle-DAG diffing.
- [target-determinator](https://github.com/bazel-contrib/target-determinator) — `cquery`-based configured target selection and Bazel edge-case rigor.
- Git `DIRC` index & LevelDB/RocksDB SSTables — sorted, stat-keyed `BDLT` / `BDLC` binary formats.
