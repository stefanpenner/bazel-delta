<p align="center">
  <a href="assets/logo-dark.jpg#gh-dark-mode-only"><img src="assets/logo-dark.jpg#gh-dark-mode-only" alt="bazel-delta" width="760" /></a>
  <a href="assets/logo-light.jpg#gh-light-mode-only"><img src="assets/logo-light.jpg#gh-light-mode-only" alt="bazel-delta" width="760" /></a>
</p>

<h1 align="center">bazel-delta</h1>

<p align="center">
  Instant, formally verified target determinator for Bazel 8 &amp; 9 in Rust — <strong>15.6 ms</strong> zero-Bazel diffs (<strong>1,200× faster</strong> than live <code>bazel query</code>).
</p>

<p align="center">
  <a href="docs/tree-diff-dark.svg#gh-dark-mode-only"><img src="docs/tree-diff-dark.svg#gh-dark-mode-only" width="1060" alt="How bazel-delta collapses Bazel's forward build tree into a 3.6 MB TGR1 reverse index for 15.6 ms zero-Bazel diffs" /></a>
  <a href="docs/tree-diff-light.svg#gh-light-mode-only"><img src="docs/tree-diff-light.svg#gh-light-mode-only" width="1060" alt="How bazel-delta collapses Bazel's forward build tree into a 3.6 MB TGR1 reverse index for 15.6 ms zero-Bazel diffs" /></a>
</p>

---

## What it does

**bazel-delta** computes the exact set of Bazel targets affected by a Git diff or merge-queue batch — in **milliseconds without starting Bazel** using a collapsed **`TGR1`** reverse index, or in a **single Bazel invocation** when falling back to live `query` / `cquery`:

- **Zero-Bazel instant** — **15.6 ms** single-commit impact (**2.3 ms/commit** across a 25-PR merge-queue batch) vs **18.9 s** for live `bazel query` (**1,200× faster**, zero Bazel server lock contention).
- **100% zero-Bazel merge-queue hit rate** — **25 / 25** real `sc-rs` commits resolved without spawning Bazel (**23/25** exact scoped runs, **2/25** true barriers, **0** missed tests), including brand-new `.rs` files in `glob()`-backed crates.
- **6× smaller, explainable graph (`TGR1` v1)** — collapses 27k actions and 39k artifacts down to **3.59 MB** raw (**171 KB** `zstd`) and answers *"why is this test running?"* with `inspect --explain-file --explain-target`.
- **Formally verified TCB** — all soundness-critical logic lives in three `#![forbid(unsafe_code)]`, zero-I/O Rust modules ([src/tgr1.rs](src/tgr1.rs), [src/tcb.rs](src/tcb.rs), [src/merkle.rs](src/merkle.rs)) backed by **Lean 4** proofs, **TLA+** model checking, and a **100-test** mechanical verifier suite.

## Performance

Measured on Apple Silicon (Bazel 9.3.3) against live **`sc-rs`** (3,097 targets, 27,739 actions, 39,495 artifacts, Bzlmod + `exec`/`wasm32` transitions, 25 real commits) and **`abseil-cpp`**:

| Metric | Live Bazel `query` | Legacy `SKR1` v2 | Collapsed `TGR1` v1 | Speedup / Reduction |
|---|---:|---:|---:|---|
| **Single-commit `mq-impact` (median)** | ~1–3 s (lock-bound) | 47.8 ms | **15.6 ms** | **3.1× faster** than `SKR1`, **~100–200×** than Bazel |
| **25-commit merge-queue batch** | ~2.5–6 s | Fell back to Bazel | **57.8 ms** (**2.3 ms/PR**) | **0 Bazel calls** |
| **Full `diff` vs `bazel query` (`sc-rs`)** | 18.9 s | 55 ms | **~15–55 ms** | **340–1,200× faster** |
| **Zero-Bazel hit rate (25 `sc-rs` commits)** | 0 / 25 (0%) | 16 / 25 (64%) | **25 / 25 (100%)** | **23/25** scoped · **2/25** true barriers |
| **Index footprint (`sc-rs`, raw / `zstd`)** | — | 21.60 MB / 724 KB | **3.59 MB / 171 KB** | **6.0× smaller** raw (**126×** `zstd` vs raw `SKR1`) |
| **Missed verify targets** | baseline | 0 | **0** | 100% sound superset (+3.1 targets avg) |
| **`abseil-cpp` full diff (258 `cc_test`s)** | 25.9 s | 75 ms | **< 50 ms** | **> 345× faster** · pruned 112 unused `.cc` rebuilds |
| **50k-target synthetic graph (Criterion)** | — | — | **2.97 ms** BFS · **307 µs** diff | ~16.8M targets/s |

Comparison across Bazel target determinators (`buildtools` / `sc-rs`, Apple Silicon):

| Mode | Tool | Bazel Calls | Cold | Warm | RAM @ 1M | Artifact (`sc-rs`) |
|---|---|---:|---:|---:|---:|---:|
| `query` | `bazel-diff` (JVM) | 2× | ~5–12 s | ~2–5 s | 4–12 GB | ~180 KB (JSON) |
| `query` | `bazel-delta` | 1× | **1,770 ms** (9 ms Rust) | **85 ms** (2.3 ms Rust) | ~150–250 MB | **12.4 KB** (`BDLT`) |
| `cquery` | `target-determinator` (Go) | 2× + 2× checkout | ~15–25 s | ~1.5–3 s | 1–3 GB | — |
| `cquery` | `bazel-delta --cquery` | 1× | **~9.8 s** (1 ms Rust) | ~200–400 ms | ~150–250 MB | **12.4 KB** (`BDLT`) |
| **Zero-Bazel** | **`bazel-delta --skr1` (`TGR1`)** | **0×** | **15.6 ms** (single PR) | **< 2 ms** (lookup) | **~30 MB** | **3.59 MB** (**171 KB** `zstd`) |

## How the Tree-to-Tree Diff Goes Fast

Bazel's dependency graph points **top-down** — from targets down through tens of thousands of actions and `DepSetOfFiles` to leaf files. Answering *"which tests depend on `shared.rs`?"* forces Bazel to load packages, lock its server, and walk the forward tree.

`bazel-delta` **inverts and collapses** that tree **once** at a baseline commit (`SKY5` Local Skycache or `bazel-delta index-skr1`) into a target-only **Compressed Sparse Row (`CSR`)** reverse graph (`TGR1`):

```text
BAZEL FORWARD TREE (slow: top-down per PR, ~18.9 s)
─────────────────────────────────────────────────────────────────────────────
//:starlift_macho_app_test
 └─▶ Action(RustLink) ─▶ DepSetOfFiles ─▶ Action(Rustc) ─▶ DepSetOfFiles
      └─▶ //crates/win64-host:win64_host (27,739 actions, 39,495 artifacts)
           └─▶ crates/win64-host/src/mem/shared.rs


TGR1 REVERSE TREE (fast: bottom-up per PR, 15.6 ms · 0 Bazel calls)
─────────────────────────────────────────────────────────────────────────────
git diff --name-status  ──▶  M crates/win64-host/src/mem/shared.rs
                              │
                              ▼  O(log N) UTF-8 binary search (4 layers)
                             L1 files[".../shared.rs"] ──▶ [win64_host]
                              │
                              ▼  u32 CSR reverse BFS (< 2 ms, touched subgraph only)
                             //crates/win64-host:win64_host
                              ├─▶ //crates/win64-host:win64_host_test
                              └─▶ //:starlift_macho_app_test   (✓ explainable chain)
```

Every changed path flows through the same deterministic **invalidation decision tree** inside the pure TCB:

```text
git diff --name-status --no-renames -z  (splits renames into D + A)
 ├─ 1. Root global (MODULE.bazel, .bazelrc + imports, --full-if)?
 │     └─▶ Full rebuild (or exact Bazel fallback if filtered)
 ├─ 2. MODULE.bazel.lock changed?
 │     ├─ Exact external repos (e.g. rules_rust) ──▶ L4 ext_repos minimal cover
 │     └─ Global / unparseable / unindexed repo  ──▶ Fail-closed Bazel fallback
 ├─ 3. Cumulative 4-layer seed (never short-circuits between layers):
 │     ├─ L1  files + pruned_files (incl. symlinks & TreeArtifacts)
 │     ├─ L2  BUILD & .bzl exact package loads (no cross-pkg InputFile leaks)
 │     ├─ L3  glob() dirs (stops at subpackage boundary) + C++ -I/-iquote (walks to root)
 │     └─ L4  Bzlmod external repo minimal target cover
 └─ 4. u32 CSR reverse BFS (+ pruned_rdeps if stale drift, + barrier test_suite expansion)
       ├─ Hit `mq-barrier` tag ──▶ Barrier (full queue gate)
       └─ Otherwise            ──▶ Scoped targets (manual pruned except --include-suite)
```

## Install

Requires Rust (`cargo`):

```bash
git clone https://github.com/stefanpenner/bazel-delta.git
cd bazel-delta
cargo install --path .
```

Or build hermetically with Bazel 9 (Linux / macOS / Windows):

```bash
bazel build --config=release //:bazel-delta
```

## Quick Start

```bash
# 1. Local edits against HEAD (excludes `manual` targets by default)
bazel-delta diff --base HEAD | xargs bazel test --build_tests_only=false

# 2. Zero-Bazel mode: build a compact TGR1 index once, then diff any PR in milliseconds
bazel-delta index-skr1 --cache-dir .git/mq/cache --branch main
bazel-delta diff --base origin/main --head HEAD --skr1 .git/mq/cache

# 3. Explain why a specific file triggered a specific target
bazel-delta inspect .git/mq/cache/baselines/latest/master-rbe_verify/rdeps.skr1 \
  --explain-file crates/win64-host/src/mem/shared.rs \
  --explain-target //:starlift_macho_app_test
# Explain: crates/win64-host/src/mem/shared.rs -> //crates/win64-host:win64_host -> //:starlift_macho_app_test

# 4. GitHub Actions PR (auto-infers origin/$GITHUB_BASE_REF..HEAD)
bazel-delta diff --gha --cquery --platforms=//:linux_x86_64

# 5. Merge queue / git-mq batch mode (auto-wires base/head/snapshots/TGR1)
bazel-delta diff --git-mq --target-pattern-file .mq/targets.txt \
  --full-if MODULE.bazel --full-if .bazelrc
bazel test --target_pattern_file=.mq/targets.txt
```

- Pass `--skr1 <file-or-cache-dir>` to auto-detect **`TGR1` v1** or legacy **`SKR1` v2** (raw or `.zst`) with **0 Bazel calls** and automatic fail-closed Bazel fallback on miss or structural drift.
- Pass `--include-manual` to include `manual` targets, `--include-suite <label>` to retain affected `manual` members of a `test_suite`, or `--json` for structured output.
- Pass `--base-snapshot <path-or-url>` and `--write-head-snapshot <path>` for `O(N+M)` `BDLT` v3 Merkle-DAG snapshot chaining alongside live Bazel queries.
- See [examples/ci-github-actions.yml](examples/ci-github-actions.yml) for a complete CI workflow.

## How Each Change Type Is Handled (`TGR1`)

| Change | What `TGR1` Does | When It Falls Back to Bazel |
|---|---|---|
| **No change** | Skips all tables and returns zero targets. | Never. |
| **Edit a source file or header** | Binary-searches L1 `files` (plus symlink referents & TreeArtifacts) and runs `target_rdeps` reverse BFS. Unused headers & inactive `select()` branches match zero targets. | Unauthenticated SHAs, structural/non-modify baseline drift, or dirty `discovers_inputs` target lacking `FEAT_DECLARED_EXTRA`. |
| **Add or remove a file in a crate** | Checks L3 `glob()` dirs up to the containing subpackage boundary (never leaking across subpackages into unrelated root `mq-barrier` targets), walks C++ `-I`/`-iquote` roots all the way to `""`, and propagates `filegroup`/rule forwarding edges. | Only in `diff` mode when exact filtering (`--rule-class`, custom `--exclude-tag`, `--include-manual`) conflicts with a `//pkg:all` wildcard. **0 fallbacks in `mq-impact`!** |
| **Edit a `BUILD` or `.bzl` file** | Looks up exact loading packages in L2 (`BUILD` owner or transitive Starlark loads), emits `//<pkg>:all`, seeds package rules, and runs reverse BFS. | Unindexed `.bzl` (e.g., repository rules), missing `FEAT_FILE_DEPS`, or non-modify `BUILD` edits in `mq-impact` (fail-closed `structural` barrier). |
| **Add or remove a `BUILD` file** | Seeds old package targets plus the nearest existing ancestor package (`//<ancestor>:all`) because files move across package boundaries. | Multiple package-boundary splits in one PR, or exact filtering with wildcards. |
| **Edit `MODULE.bazel.lock`** | Strictly diffs changed external repos (~2 ms), seeds L4 `ext_repos` minimal target cover + `MODULE.bazel.lock` in L1, and runs reverse BFS. | Any changed repo missing from L4, or global/unparseable lockfile change. |
| **Stale baseline (`main` moved)** | Computes strict `baseline..base` drift; for modify-only drift, widens touched targets through `pruned_rdeps` least-fixed-point before running PR BFS. | Any `BUILD`, `.bzl`, `MODULE.bazel.lock`, or `A`/`D`/`T` drift, or failed git drift diff. |

## Formal Verification & TCB

Every soundness-critical decision executes inside three isolated, `#![forbid(unsafe_code)]`, zero-I/O modules:

- **[src/tgr1.rs](src/tgr1.rs)** — `TGR1` v1 CRC32-verified wire format, strict unsigned UTF-8 key ordering, external-target contraction, cycle-safe `target_rdeps` + `pruned_rdeps` least-fixed-point evaluator, and shortest-path `--explain-file` tracer.
- **[src/tcb.rs](src/tcb.rs)** — strict `CanonicalPath` & 1-byte git status admission, root-global & external repo matching, 3-variant `LockChange` enum, legacy `SKR1` v2 evaluator, unified `TargetFilter`, and `mq-impact` classifier.
- **[src/merkle.rs](src/merkle.rs)** — zero-copy canonical node hashing (`hash_merkle_node_mut`), full per-member SCC cycle hashing (`hash_merkle_scc`), `O(N+M)` sorted snapshot merge-diff, and bounds-checked CSR BFS.

Mechanically verified on every change:

```bash
./autoresearch.checks.sh               # -D warnings, 100 unit/E2E/verifier tests, Lean 4, TLA+
tlc spec/InvertedActionCache.tla       # 4,416-state model check of 4-layer soundness + drift + fallbacks
cargo bench --bench graph_bench -- --sample-size 20
```

- **Lean 4** ([spec/MerkleDag.lean](spec/MerkleDag.lean)): machine-checked prefix-free canonical preimage injectivity for DAG nodes and SCC cycles (0 `sorry`).
- **TLA+** ([spec/InvertedActionCache.tla](spec/InvertedActionCache.tla), [spec/MerkleDag.tla](spec/MerkleDag.tla)): exhaustive safety check across all 4 index layers, declared-input overlays, stale-drift widening, package splits, `mq-barrier` ordering, and fail-closed Bazel fallbacks.
- **Verifier & differential suite** ([tests/tgr1_verifier.rs](tests/tgr1_verifier.rs), [tests/tcb_verifier.rs](tests/tcb_verifier.rs)): static isolation/LOC lock, 50-graph `SKR1 ⊆ TGR1` differential oracle, 100-graph Merkle mutation oracle, 500-case MQ classifier fuzzer, and real Bazel 9 E2E tests.

> **Binary Formats:** **`TGR1` v1** ([src/tgr1.rs](src/tgr1.rs)) is the collapsed target-only reverse index emitted by `bazel-delta index-skr1` and `SKY5` Local Skycache (raw or `.zst`, CRC32 over header + payload). **`SKR1` v2** ([src/skr1.rs](src/skr1.rs)) remains transparently supported on read. **`BDLT` v3** ([src/snapshot.rs](src/snapshot.rs)) is the zstd-compressed label-sorted snapshot format; **`BDLC` v2** ([src/cache.rs](src/cache.rs)) is the persistent `(mtime, size, ino, exec)` BLAKE3 file stat cache.

## Prior Art & Credits

- [@rbosetti](https://github.com/rbosetti) — for the inverted action-cache reverse index idea that powers `bazel-delta`'s zero-Bazel `SKR1` / `TGR1` path.
- [bazel-diff](https://github.com/Tinder/bazel-diff) — decoupled target-hash snapshots and Merkle-DAG diffing.
- [target-determinator](https://github.com/bazel-contrib/target-determinator) — `cquery`-based configured target selection and Bazel edge-case rigor.
- Git `DIRC` index & LevelDB/RocksDB SSTables — sorted, stat-keyed `BDLT` / `BDLC` binary formats.
