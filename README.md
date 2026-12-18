<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.jpg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.jpg" />
  <img src="assets/logo-dark.jpg" alt="bazel-delta" width="100%" />
</picture>

# bazel-delta

Fast, formally verified target determinator for Bazel 8 & 9 in Rust. Computes affected rules from either a **single Bazel invocation** (Git diffs + `MODULE.bazel.lock` digests + optional `BDLT` snapshots) or **zero Bazel invocations** using a prebuilt **`SKR1`** reverse index.

All soundness-critical decisions execute inside an isolated, pure Trusted Computing Base ([src/tcb.rs](src/tcb.rs) + [src/merkle.rs](src/merkle.rs), `#![forbid(unsafe_code)]`, zero I/O) backed by Lean 4 proofs, TLA+ model checking, and a mechanical verifier suite.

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
- Pass `--skr1 <file-or-cache-dir>` to resolve affected targets directly from an `SKR1` reverse index with **0 Bazel calls** (falls back cleanly to Bazel on miss, version mismatch, or structural drift).
- Pass `--include-manual` to include `manual` targets, `--include-suite <label>` to keep affected `manual` members of a `test_suite`, or `--json` for structured output (verbose `-v` logs write to `stderr`).
- See [examples/ci-github-actions.yml](examples/ci-github-actions.yml) for a complete CI workflow.

## Zero-Bazel Mode (`SKR1` Reverse Index)

### How It Works

Bazel tracks build dependencies forward:

```text
target -> action -> DepSetOfFiles -> input file
```

`SKR1` flips that graph backwards once at a baseline commit and saves four compact CSR tables to `rdeps.skr1` (format **v2**, CRC32-checked across header `feature_flags` + payload, with strict `FEAT_TARGET_META` and `FEAT_WORKSPACE_COMPLETE` admission checks):

1. **Action graph:** maps each input file (plus workspace symlink referents) through `DepSetOfFiles` and actions to output files and targets (including forwarding edges for `build_test`, `filegroup`, and `alias`).
2. **BUILD & `.bzl` map (`FileDeps`):** maps each `BUILD` and `.bzl` file to the packages and targets that load it.
3. **`glob()` map (`ListingDeps`):** maps each globbed directory to the packages and targets that scan it.
4. **External & header map:** maps each external repository name to dependent targets, and each C/C++ `-I`/`-iquote` include root to compiling targets.

When a diff arrives, `bazel-delta` answers it without starting Bazel:

1. Run `git diff --name-status --no-renames -z` to strictly classify every path (`A`, `M`, `D`, or `T`, with renames/copies split into `D` + `A`).
2. Cumulatively seed all matching `SKR1` layers for each changed path.
3. Walk backwards (bounds-checked CSR reverse BFS) from seeded files and target outputs until every downstream target is reached, expanding reached members to any containing `mq-barrier` `test_suite`.
4. Check `mq-barrier` tags first, then filter out `manual` targets (except members of requested suites).
5. Return the target list, or fall back cleanly to Bazel if any safety guard triggers.

You can build `rdeps.skr1` in two ways:
1. **Standalone:** `bazel-delta index-skr1` (runs `aquery --include_pruned_inputs` for transitioned actions + `query` for rule tags/suites; additive workspace-complete queries like `//...` or `//... + //rbe:verify_matrix` set `FEAT_WORKSPACE_COMPLETE`).
2. **Inside `SKY5` Local Skycache:** Bazel writes `rdeps.skr1` directly from Skyframe RAM in ~2–3 s (either during full `SKY5` upload or standalone via `--experimental_local_skycache_rdeps_out`). *(Requires `SKR1` v2 header CRC + `FEAT_WORKSPACE_COMPLETE`; older v1 files are safely skipped with automatic Bazel fallback.)*

### How Each Change Type Is Handled

| Change | What `SKR1` Does | When It Falls Back to Bazel |
|---|---|---|
| **No change** | Skips all tables and returns zero targets. | Never. |
| **Edit a source file or header** | Looks up the path (symlink aliases & TreeArtifact prefixes) in the action graph and runs reverse BFS. Unused headers and inactive `select()` branches match zero actions. | Unauthenticated SHAs, stale baseline with structural/non-modify drift, or dirty `discovers_inputs` action lacking per-action `FEAT_DECLARED_OVERLAY`. |
| **Edit a `BUILD` or `.bzl` file** | Looks up the file in `FileDeps`, emits `//<pkg>:all` for every loading package, seeds the file and those packages' targets, and runs reverse BFS. | Unindexed `.bzl` (e.g., repository rules), missing `FileDeps`, or exact filtering (`--include-suite`, `--rule-class`, custom `--exclude-tag`, `--include-manual`) active with wildcards. |
| **Add or remove a source file or header** | Checks `ListingDeps` on the parent and every ancestor directory for `glob()` callers (or emits `//<pkg>:all` if the index has no `ListingDeps`). Also hits targets with matching `-I` include roots (including extensionless `#include "config"` shadowing) and seeds the action graph. Runs reverse BFS. | Exact filtering (`--include-suite`, `--rule-class`, custom `--exclude-tag`, `--include-manual`) active when a `//<pkg>:all` wildcard is emitted. |
| **Add or remove a `BUILD` file** *(package split/merge)* | Emits `//<new_pkg>:all` (unless deleted), seeds old targets from `FileDeps`, and seeds the nearest existing ancestor package (`//<ancestor>:all` + rules) because files move across package boundaries. | Simultaneous multiple package-boundary additions/deletions in one PR, or exact filtering active with wildcards. |
| **Edit `MODULE.bazel.lock`** | Diffs changed external repos strictly, looks up each repo in Layer 4, seeds `MODULE.bazel.lock` in the action graph (catching formatting-only consumers), and runs reverse BFS. | Any changed repo has no Layer 4 match, or the lockfile diff has global/unparseable changes. |
| **Edit a root config file** | `--full-if` matches always return a full rebuild immediately (preserving `--include-suite`). Built-in root globals (`MODULE.bazel`, `.bazelrc` + recursive imports, `.bazelversion`, `REPO.bazel`, `WORKSPACE*`, `.bazelignore`) return a full rebuild when unfiltered. | Built-in root globals when exact filtering (`--rule-class`, custom `--exclude-tag`, or `--include-manual`) is requested. |
| **Stale baseline (`main` moved)** | Computes strict `baseline..base` drift. For modify-only drift, widens touched actions to their full declared inputs before running PR BFS. | Any `BUILD`, `.bzl`, `MODULE.bazel.lock`, `A`/`D`/`T` drift, failed git drift diff, or a dirty `discovers_inputs` action without per-action declared-input coverage. |

## Architecture & Formal Verification

Every soundness-critical rule across `SKR1`, `Bazel query/cquery`, `BDLT v3` snapshots, and `mq-impact` is isolated into two `#![forbid(unsafe_code)]`, zero-I/O modules:

- **[src/merkle.rs](src/merkle.rs)** (~280 code LOC): zero-copy canonical node hashing (`hash_merkle_node_mut`), full per-member SCC topology hashing (`hash_merkle_scc`), strict sorted snapshot merge-diff, CSR validation, and bounds-checked reverse BFS.
- **[src/tcb.rs](src/tcb.rs)** (~610 code LOC): strict `CanonicalPath` & 1-byte git status admission, root-global & external repo matching, 3-variant `LockChange` enum, pure raw `SKR1` evaluator, unified `TargetFilter`, and `mq-impact` classifier.

Mechanically verified by:
- **Lean 4** ([spec/MerkleDag.lean](spec/MerkleDag.lean)): machine-checked prefix-free canonical preimage injectivity for both DAG nodes and SCC cycles (0 `sorry`).
- **TLA+** ([spec/InvertedActionCache.tla](spec/InvertedActionCache.tla), [spec/MerkleDag.tla](spec/MerkleDag.tla)): 4,416-state model check covering all 4 SKR1 layers, per-action declared-overlay coverage, stale-drift widening, package boundary splits, `mq-barrier` ordering, and independent Bazel fallback reachability.
- **Verifier & stress suite** ([tests/tcb_verifier.rs](tests/tcb_verifier.rs)): static isolation/width/LOC lock on `src/tcb.rs` + `src/merkle.rs`, randomized pushdown/Merkle/MQ fuzzers, and real Bazel 9 E2E tests.

## Why This Exists

- **One Bazel call, one checkout:** No second `git checkout` or second `cquery` per PR.
- **Granular Bzlmod eviction:** Diffs `MODULE.bazel.lock` per external repo (~2 ms) instead of invalidating the entire workspace or walking `output_base/external/`.
- **Both modes in one binary:** Unconfigured `query` (3–5× faster in Bazel) and platform-aware `--cquery` (`select()` + multi-config transitions + child `configuration_id` hashing).
- **Supermassive-repo footprint:** Interned `u32` graph, CSR `rdeps`, parallel chunked `streamed_proto` decode, BLAKE3 + `BDLC` stat cache.

## Invalidation Tree

```text
1. MODULE.bazel.lock strict diff (git show BASEREF..HEAD — ~2 ms)
   ├─ Unchanged / 0 changed repos → //...:* (no external traversal)
   ├─ 1–200 changed repos         → //...:* + rdeps(//..., filter(<repos>, deps(//...)))
   ├─ >200 changed repos          → deps(//...) (avoids Java regex / argv cliff)
   └─ Global / unparseable        → full rebuild (//... + --include-suite)

2. Root .bazelversion, .bazelrc (+ imports), MODULE.bazel, REPO.bazel, WORKSPACE*, .bazelignore, or --full-if?
   ├─ --full-if matched → full rebuild patterns (//... + --include-suite)
   ├─ Root global       → seed all graph targets (filtered by --rule-class / tags)
   └─ Otherwise         → CSR rdeps from changed files (incl. symlink referents, deleted globbed
                          files, BUILD package + ancestor boundary splits, and changed external repos)

3. --base-snapshot loaded?
   ├─ Yes → union with O(N+M) Merkle-DAG snapshot diff (BDLT v3)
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
| **Reverse index** | **`bazel-delta --skr1`** | **0×** | **~25–55 ms** (batch/diff) | **~1 ms** (lookup) | **~100 MB** | **4.6 MB** (`index-skr1`) / **20 MB** (`SKY5`) |

Real-world validations (0 missed compatible tests):
- **`abseil-cpp` (Java `SKY5` → `SKR1` → Rust `bazel-delta`):** **75 ms** vs **25.9 s** `bazel query` (**345× faster**; 0/258 missed `cc_test`s, and pruned 112 unnecessary `cc_library` recompiles on `.cc` edits).
- **`sc-rs` (Rust Bzlmod + `exec`/`wasm32` + `//rbe:verify_matrix`):** **55 ms** `diff --skr1` vs **18.9 s** `bazel query` (**342× faster**), **24.6 ms** 7-commit `mq-impact` batch (0 Bazel calls; pruned 13–21 inactive-platform/wasm32 targets per commit).
- **Synthetic 50k-target Criterion benchmarks:** **2.97 ms** wide monorepo (~16.8M targets/s), **13.66 ms** deep serial chain, **307 µs** snapshot diff.

> **Formats:** **`SKR1` v2** ([src/skr1.rs](src/skr1.rs)) is a CRC32-checked (header + payload) CSR inverted action/analysis index (raw or `.skr1.zst`). **`BDLT` v3** ([src/snapshot.rs](src/snapshot.rs), cache key `bdlt3`) is a zstd-compressed, label-sorted binary snapshot (`O(N+M)` merge diff with strict trailing-byte and metadata validation). **`BDLC` v2** ([src/cache.rs](src/cache.rs), cache key `bdlc2`) is a persistent `(mtime, size, ino, exec)` BLAKE3 file stat cache.

## Soundness Boundaries & Mitigations

| Boundary | Built-in Mitigation |
|---|---|
| **`.bzl` edits, deleted inputs, package splits, imported `.bazelrc`** | `SKR1` Layer 2 `FileDeps` + Layer 3 `ListingDeps` + ancestor boundary seeding; Bazel `diff` without `--base-snapshot` also seeds containing/ancestor packages on deleted files & `BUILD` boundary edits and follows recursive `.bazelrc` imports; add custom triggers via `--full-if` / `--seed-filepaths`. |
| **Workspace symlinks** | `BuildGraph` and `SKR1` track workspace-relative symlink referents; `BDLT` content hashing (`hash_file`) hashes symlink targets, symlinked directories recursively, and referent executable bits. |
| **Reproducible extensions / `local_path_override`** | Pass `-q 'deps(//...)' --cache stat.bdlc` to BLAKE3-hash external files on disk with stat caching (omit `--cache` when strict re-hashing against same-mtime/size/ino overwrites is required). |
| **Multi-platform / `select()` / transitions** | Use `--skr1` per platform/flag config (captures `exec` and transitioned deps automatically) or `--cquery --platforms=<label>` per CI platform leg. |

## Build & Verify

```bash
./autoresearch.checks.sh                          # -D warnings, unit/integration/verifier tests, TLA+ (tlc), Lean 4 (lean)
tlc spec/InvertedActionCache.tla                  # Verify SKR1 4-layer soundness + stale-drift widening + fallback invariants
cargo bench --bench graph_bench -- --sample-size 20
bazel build --config=release //:bazel-delta       # Hermetic Bazel 9 build (Linux/macOS/Windows)
```

## Prior Art & Credits

- [bazel-diff](https://github.com/Tinder/bazel-diff) — decoupled target-hash snapshots and Merkle-DAG diffing.
- [target-determinator](https://github.com/bazel-contrib/target-determinator) — `cquery`-based configured target selection and Bazel edge-case rigor.
- Git `DIRC` index & LevelDB/RocksDB SSTables — sorted, stat-keyed `BDLT` / `BDLC` binary formats.
