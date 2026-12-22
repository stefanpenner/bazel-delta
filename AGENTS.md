# Engineering Guardrails (`bazel-delta`)

This document codifies non-negotiable engineering rules for all humans and coding agents working on `bazel-delta`. Every PR and commit must satisfy all five guardrails below.

## Repository Map

- `src/tcb.rs`, `src/merkle.rs`, `src/tgr1.rs` — Pure, zero-I/O Trusted Computing Base (TCB): canonical paths, git status parsing, root-global/external-repo policy, injective Merkle/SCC hashing, CSR/BFS validation, MQ classification, and collapsed target reverse graph (`TGR1`).
- `src/proto.rs`, `src/aquery.rs` — Streaming protobuf decoders for Bazel `build.proto` (`query`/`cquery`) and `analysis_v2.proto` (`aquery`), plus the inverted action index (`BDLA`).
- `src/graph.rs`, `src/hasher.rs`, `src/snapshot.rs`, `src/skr1.rs`, `src/mq_impact.rs`, `src/bazel.rs`, `src/bzlmod.rs`, `src/git.rs`, `src/cache.rs`, `src/main.rs` — Graph ingestion, Merkle hashing, snapshot diffing (`BDLT`), action-level reverse index (`SKR1`), merge-queue impact engine, Bazel/Bzlmod/Git drivers, and CLI.
- `spec/` — Formal TLA+ models (`MerkleDag.tla`, `InvertedActionCache.tla`) and Lean 4 proofs (`MerkleDag.lean`).
- `tests/` — Hermetic model/TCB verifiers (`nemesis_model.rs`, `tgr1_verifier.rs`, `differential_and_bva.rs`) plus real Bazel/Git end-to-end suites (`bazel_e2e.rs`, `aquery_inverted_index.rs`, `codex_adversarial.rs`, `nemesis_system.rs`, `tcb_verifier.rs`).
- `BUILD.bazel` — Hermetic Bazel build and test targets (`bazel_delta`, `bazel-delta`, and pure `rust_test` suites).
- `autoresearch.sh` / `autoresearch.checks.sh` — Performance benchmark harness and mandatory correctness gate.

---

## 1. Boundary Witness Rule

Never ship a fix for a Bazel, Git, filesystem/symlink, Bzlmod, or CLI boundary bug backed only by hand-constructed `Target { ... }` / `Rule { ... }` protos or synthetic in-memory graphs.

- **Reproduce on the real boundary first:** Write a failing witness test exercising real `bazel` (`query`, `cquery`, `aquery`, or `build`) and/or real `git` (`diff`, `status`, `worktree`) before implementing the fix.
- **Keep the witness permanently:** Land the real-boundary regression test alongside the fix (in `tests/bazel_e2e.rs`, `tests/aquery_inverted_index.rs`, `tests/codex_adversarial.rs`, `tests/nemesis_system.rs`, or `tests/tcb_verifier.rs`), using `common::BazelShutdownGuard` so temporary Bazel servers never leak.
- **Synthetic tests complement, never replace:** Model/property tests (`tests/nemesis_model.rs`, `tests/differential_and_bva.rs`, `tests/tgr1_verifier.rs`) verify algorithmic invariants and fault handling; they do not substitute for real-Bazel/real-Git boundary evidence.

## 2. Schema Discipline

Never hand-edit protobuf wire tags, field types, or `Attribute.Discriminator` integers without verifying them against upstream Bazel schemas.

- **Upstream source of truth:** Verify every `#[prost(...)]` tag and enum integer in `src/proto.rs` against Bazel's `src/main/protobuf/build.proto`, and every `aquery`/`cquery` decoder tag in `src/proto.rs` and `src/aquery.rs` against `src/main/protobuf/analysis_v2.proto`.
- **Empirical wire check:** Confirm schema changes against real `bazel query --output=streamed_proto`, `bazel cquery --output=streamed_proto`, or `bazel aquery --output=streamed_proto` output across supported Bazel versions (Bazel 8 & 9).
- **Fail-closed binary formats:** For `BDLT`, `BDLC`, `SKR1`, and `TGR1`, reject unknown magic/version, reserved feature/target flag bits, out-of-bounds CSR offsets, CRC mismatches, and trailing EOF bytes—never silently truncate or ignore unrecognized critical metadata.

## 3. Single-Policy Rule

Route all CLI commands and impact engines (`generate-hashes`, `diff`, `get-impacted-targets`, `mq-impact`, `BuildGraph`, `SKR1`, `TGR1`, `aquery`) through shared policy helpers—never duplicate policy branches across engines.

- **Seeds & global invalidation:** Use `bazel::discover_default_seeds`, `mq_impact::extract_module_bazel_paths`, `tcb::is_root_global`, `tcb::ext_repo_matches`, and `bzlmod::build_external_pushdown_query`.
- **Provenance & admission:** Use `snapshot::SnapshotProvenance`, `snapshot::try_diff_snapshots`, `merkle::validate_sorted_labels`, and `merkle::validate_csr`.
- **Path & change classification:** Use `tcb::CanonicalPath`, `tcb::parse_git_status_strict`, `tcb::build_file_package`, `tcb::is_build_file`, `tcb::is_bzl_file`, `tcb::precheck_mq_path`, `tcb::validate_mq_item_paths`, `tcb::classify_mq_item`, `tcb::target_matches_filter`, and `tcb::full_rebuild_patterns`.
- **Rule of thumb:** If a soundness rule or fallback condition must apply in more than one engine, lift it into `src/tcb.rs` (or its owning shared helper) and call it from every engine rather than copy-pasting conditions.

## 4. TCB Discipline

Keep the Trusted Computing Base minimal, pure, human-auditable, and formally aligned with `spec/`.

- **Strict isolation (`#![forbid(unsafe_code)]`, zero I/O):** `src/tcb.rs`, `src/merkle.rs`, and `src/tgr1.rs` must forbid `unsafe_code` and contain zero filesystem, process, environment, or network calls (`std::fs`, `std::process`, `std::env`, `std::net`, `Command::new`).
- **Auditable LOC & line-width budgets** (mechanically locked by `tests/tcb_verifier.rs` and `tests/tgr1_verifier.rs`):
  - `src/tcb.rs`: <= 620 non-comment code lines, <= 110 chars/line.
  - `src/merkle.rs`: <= 280 non-comment code lines, <= 110 chars/line.
  - `src/tgr1.rs`: `#![forbid(unsafe_code)]`, zero I/O, <= 110 chars/line.
- **Formal spec alignment:** Changes to Merkle/SCC encoding, graph traversal, or inverted action-cache (`SKR1`/`TGR1`) soundness invariants must keep `spec/MerkleDag.tla`, `spec/MerkleDag.lean`, and `spec/InvertedActionCache.tla` in sync and passing `tlc` and `lean`.

## 5. Pre-Commit Verification Gate

Before every commit, run the full verification gate and ensure every check passes with zero warnings or regressions:

```bash
./autoresearch.checks.sh && bazel test //...
```

- **What the gate enforces:**
  1. `git diff --check` (no trailing whitespace or unresolved conflict markers).
  2. `CARGO_BUILD_RUSTC_WRAPPER="" RUSTFLAGS="-D warnings" cargo build --release --bin bazel-delta` (warning-free release build).
  3. `RUSTFLAGS="-D warnings" cargo test --all-targets` (unit, integration, bench targets, TCB locks, and real Bazel/Git suites with warnings denied).
  4. `tlc spec/MerkleDag.tla` and `tlc spec/InvertedActionCache.tla` (TLA+ model checking).
  5. `lean spec/MerkleDag.lean` (Lean 4 proof verification).
  6. `bazel test //...` (hermetic Bazel build & tests with **zero** `"There were tests whose specified size is too big"` warnings).
- **Bazel hygiene:** Keep `BUILD.bazel` test targets hermetic and accurately sized (`size = "small"` / `"medium"`). Do not break `autoresearch.sh` structured `METRIC` output.
