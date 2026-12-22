# External Boundary Axiom Registry (`bazel-delta`)

`spec/MerkleDag.lean`, `spec/MerkleDag.tla`, and `spec/InvertedActionCache.tla` prove soundness and precision of the abstract hashing and reverse-invalidation kernels **under the assumption** that external boundaries (Git, Bazel `query`/`cquery`, Bazel `aquery`, filesystem/stat-cache/symlinks, and config/seed fingerprinting) supply faithful facts.

Every boundary axiom below is mechanically locked 1-to-1 to an executable contract test in [tests/axiom_boundary_contracts.rs](../tests/axiom_boundary_contracts.rs) by `axiom_registry_completeness_lock`.

---

## 1. Git Boundary Axioms (`AX-GIT-*`)

| Axiom ID | Boundary Guarantee | Formal Spec Dependency | Production Enforcement | Contract Test |
|---|---|---|---|---|
| `AX-GIT-01` | Historical file reads (`git show <ref>:./<path>`) resolve relative to the Bazel workspace even when nested inside a Git subdirectory, returning `Ok(None)` only when the ref is valid and the path is absent. | `InvertedActionCache.tla`: `RawTrueImpactedAt("LOCK", ...)`, `ExtRepoTargets`, `Soundness` | `src/git.rs::read_file_at_ref`, `src/git.rs::diff_bzlmod_lockfile_strict` | `ax_git_01_nested_workspace_read_file_at_ref` |
| `AX-GIT-02` | Retargeting a tracked symlink (`120000 -> 120000`) upgrades Git's `M` status to `TypeChanged` (`T`) so stale-drift widening fails closed instead of treating referent changes as plain file edits. | `InvertedActionCache.tla`: `GuardNonModifyDrift`, `DriftIsSafeForSkr1`, `Soundness` | `src/skr1.rs::git_name_status` | `ax_git_02_symlink_120000_upgrades_to_type_changed` |
| `AX-GIT-03` | Git diffs pass `--no-renames` so file moves split into explicit `Deleted` + `Added` records, and strict status parsing rejects unexpanded `R`/`C`/unknown codes. | `InvertedActionCache.tla`: `ValidPrPair`, `GuardNonModifyDrift`, `ListingDepTargets`, `Soundness` | `src/skr1.rs::git_name_status`, `src/tcb.rs::parse_git_status_strict` | `ax_git_03_no_renames_splits_into_delete_and_add` |
| `AX-GIT-04` | Working-tree diffing (`head == ""`) appends untracked non-ignored files (`git ls-files --others --exclude-standard -z`) as `Added` so newly created `glob()` sources, headers, and `BUILD` files are never missed. | `InvertedActionCache.tla`: `prKind = "A"`, `ListingDepPkgs`, `RawTrueImpactedAt`, `Soundness` | `src/skr1.rs::git_name_status` | `ax_git_04_untracked_working_tree_files_emitted_as_added` |
| `AX-GIT-05` | Git diffs use `-z` and `core.quotePath=false` so paths containing spaces, quotes, and non-ASCII Unicode are preserved losslessly without escaping or whitespace trimming. | `InvertedActionCache.tla`: `prFile`, `driftFiles`, `Soundness`; `MerkleDag.lean`: `encodeBytes_prefix_free` | `src/skr1.rs::git_name_status`, `src/git.rs::changed_files`, `src/tcb.rs::CanonicalPath::parse` | `ax_git_05_whitespace_and_unicode_z_lossless_paths` |
| `AX-GIT-06` | Invalid or unresolvable Git refs fail closed with `Err` in `read_file_at_ref`, `changed_files`, and `git_name_status` (never silently `Ok(None)` or empty change sets). | `InvertedActionCache.tla`: `GuardDriftFetch`, `FailClosedDriftFetchInv`, `GuardRevisionAuth`, `RevisionAuthGuardInv` | `src/git.rs::read_file_at_ref`, `src/git.rs::changed_files`, `src/skr1.rs::git_name_status` | `ax_git_06_invalid_ref_fails_closed` |
| `AX-GIT-07` | Live workspace analysis fails closed when checked-out `HEAD` disagrees with requested `req.base_sha` (`mq-impact` -> `BarrierClass::ErrorOrTimeout`) or explicit `--head` (`diff` -> full rebuild `//...`). | `InvertedActionCache.tla`: `GuardRevisionAuth`, `RevisionAuthGuardInv`, `Soundness`, `BarrierSoundness` | `src/mq_impact.rs::run_mq_impact`, `src/main.rs` (`diff` `checkout_head_mismatch`) | `ax_git_07_checkout_head_and_req_base_sha_mismatch_fails_closed` |

---

## 2. Bazel `query` / `cquery` Boundary Axioms (`AX-QUERY-*`)

| Axiom ID | Boundary Guarantee | Formal Spec Dependency | Production Enforcement | Contract Test |
|---|---|---|---|---|
| `AX-QUERY-01` | Unconfigured `bazel query` passes `--noproto:flatten_selects` so `select()` branches remain intact in `Attribute.selector_list` and branch edits strictly change `NodePreimage.intrinsic`. | `MerkleDag.lean`: `NodePreimage`, `encodeNode_injective`, `merkle_soundness`; `MerkleDag.tla`: `SoundInvalidation` | `src/bazel.rs::query_build_graph_once`, `src/graph.rs::hash_rule_intrinsic` | `ax_query_01_noproto_flatten_selects_passed_and_preserves_selects` |
| `AX-QUERY-02` | `Rule.skylark_environment_hash_code` (proto field 12) is decoded and folded into rule intrinsic digests so Starlark `_impl` changes invalidate targets and transitive dependents. | `MerkleDag.lean`: `NodePreimage.intrinsic`, `encodeNode_injective`, `merkle_dep_propagation`; `MerkleDag.tla`: `SoundInvalidation` | `src/proto.rs::Rule`, `src/graph.rs::hash_rule_intrinsic` | `ax_query_02_skylark_environment_hash_code_sensitivity` |
| `AX-QUERY-03` | Relative `SourceFile.location` paths (e.g. under `--relative_locations`) resolve against `workspace_root` rather than process CWD so source hashing reads the true workspace file. | `MerkleDag.lean`: `ContentDigest.sourceFile`, `encodeNode_injective`, `merkle_soundness`; `MerkleDag.tla`: `SoundInvalidation` | `src/graph.rs::BuildGraph::ingest_target` | `ax_query_03_relative_locations_resolved_under_workspace_root` |
| `AX-QUERY-04` | Partial `--keep_going` exit code `3` tags `BuildGraph.partial_keep_going = true` (and fails closed when `keep_going = false`), and `Snapshot::provenance_matches` rejects partial snapshots. | `MerkleDag.tla`: `SoundInvalidation`; `InvertedActionCache.tla`: `Soundness` | `src/bazel.rs::query_build_graph_once`, `src/snapshot.rs::Snapshot::provenance_matches` | `ax_query_04_partial_keep_going_exit3_provenance_tagging` |
| `AX-QUERY-05` | `streamed_proto` base-128 varint readers (`query`, `cquery`, `aquery`) reject 10-byte overflow varints (`shift == 63 && b > 1`), >10-byte varints, truncated varints, and oversized frames without wraparound or OOM. | `MerkleDag.lean`: `encodeBytes_prefix_free`; `InvertedActionCache.tla`: `Soundness` | `src/proto.rs::read_varint`, `src/proto.rs::read_checked_frame_len`, `src/aquery.rs::read_varint` | `ax_query_05_ten_byte_varint_overflow_rejection` |

---

## 3. Bazel `aquery` Boundary Axioms (`AX-AQUERY-*`)

| Axiom ID | Boundary Guarantee | Formal Spec Dependency | Production Enforcement | Contract Test |
|---|---|---|---|---|
| `AX-AQUERY-01` | `query_action_index` rejects `--noinclude_artifacts` / `--include_artifacts=false` and appends `--include_artifacts` after caller flags so action artifact graphs are never stripped. | `InvertedActionCache.tla`: `UseAquerySkeleton`, `DeclaredInputs`, `ActionOutput`, `Soundness` | `src/aquery.rs::query_action_index` | `ax_aquery_01_noinclude_artifacts_rejected` |
| `AX-AQUERY-02` | When `include_pruned_inputs == true`, `query_action_index` rejects conflicting `--noinclude_pruned_inputs` / `--include_pruned_inputs=false` flags and appends `--include_pruned_inputs` last. | `InvertedActionCache.tla`: `GuardDeclaredOverlay`, `DeclaredOverlayGuardInv`, `ActionHasOverlay`, `StaleDriftWideningWorks` | `src/aquery.rs::query_action_index` | `ax_aquery_02_noinclude_pruned_inputs_conflict_rejected` |
| `AX-AQUERY-03` | Bazel 8/9 canonical main-repo prefixes (`@@//`, `@//`) and shorthand package labels normalize uniformly to `//pkg:target` across `aquery` targets, packages, and queries. | `InvertedActionCache.tla`: `ExistingTargets`, `TargetPkg`, `Soundness`; `MerkleDag.lean`: `encodeNode_injective` | `src/label.rs::normalize_label`, `src/aquery.rs::InvertedActionIndex::from_streamed_proto` | `ax_aquery_03_canonical_main_repo_double_at_normalization` |
| `AX-AQUERY-04` | `attach_declared_overlay` and `patch_from_scoped` preserve `TreeArtifact` directory prefixes, and `patch_from_scoped` clears `includes_declared_inputs` when patching from a pruned scoped index. | `InvertedActionCache.tla`: `GuardPatchDowngradesOverlay`, `MainDriftsWithPrunedPatch`, `DeclaredOverlayGuardInv`, `Soundness` | `src/aquery.rs::InvertedActionIndex::attach_declared_overlay`, `src/aquery.rs::InvertedActionIndex::patch_from_scoped` | `ax_aquery_04_overlay_and_scoped_patch_preserve_tree_artifacts_and_downgrade_cert` |
| `AX-AQUERY-05` | `index-skr1` wraps plain workspace queries in `deps(...)` so external-repo action intermediaries (`main -> @@ext -> main`) are captured and contracted cleanly across `InvertedActionIndex -> SKR1 -> TGR1`. | `InvertedActionCache.tla`: `ReachableArtifacts`, `StepForward`, `GuardForwardingBuildTest`, `Soundness` | `src/main.rs` (`index-skr1` `deps(...)`), `src/skr1.rs::Skr1Index::from_action_index`, `src/tgr1.rs::Tgr1Index::from_skr1` | `ax_aquery_05_deps_external_action_intermediaries_preserved` |

---

## 4. Filesystem & Stat-Cache Boundary Axioms (`AX-FS-*`)

| Axiom ID | Boundary Guarantee | Formal Spec Dependency | Production Enforcement | Contract Test |
|---|---|---|---|---|
| `AX-FS-01` | `BDLC v3` stat cache keys on `(mtime_ns, ctime_ns, size, ino, dev, exec)` so same-size overwrites with restored `mtime` or differing `dev`/`ctime_ns` invalidate the cache, while symlinks bypass stat caching. | `MerkleDag.lean`: `ContentDigest.sourceFile`, `merkle_soundness`; `MerkleDag.tla`: `SoundInvalidation` | `src/cache.rs::FileHashCache`, `src/cache.rs::stat_key` | `ax_fs_01_bdlc_v3_ctime_dev_same_size_restored_mtime_invalidation` |
| `AX-FS-02` | `hash_file` incorporates executable bits (`0o100`), recursively hashes symlink-to-directory contents and symlink-to-file exec bits, distinguishes dangling symlinks, and rejects symlink/dir cycles past `MAX_SYMLINK_DIR_DEPTH` (64). | `MerkleDag.lean`: `ContentDigest.sourceFile`, `encodeContent_prefix_free`, `merkle_soundness`; `MerkleDag.tla`: `SoundInvalidation` | `src/hasher.rs::hash_file`, `src/hasher.rs::hash_file_bounded`, `src/hasher.rs::hash_dir_contents` | `ax_fs_02_hash_file_symlink_dir_exec_bit_and_depth_cap` |
| `AX-FS-03` | `BuildGraph::resolve_source_stubs_and_symlinks` traces directory-component symlinks and multi-hop symlink chains, mapping every intermediate link and final referent back to the logical `SourceFile` node. | `MerkleDag.tla`: `SoundInvalidation`; `InvertedActionCache.tla`: `FallbackReached`, `Soundness` | `src/graph.rs::BuildGraph::resolve_source_stubs_and_symlinks`, `src/graph.rs::collect_symlink_aliases`, `src/graph.rs::BuildGraph::source_nodes_for_path` | `ax_fs_03_dir_component_and_multihop_symlink_aliasing` |
| `AX-FS-04` | Persistent writes (`Snapshot`, `FileHashCache`, `Skr1Index`, `Tgr1Index`) write via sibling temp file + `sync_all` + atomic `rename`, leaving zero temp dotfiles on success or failure. | `MerkleDag.lean`: `merkle_soundness`, `merkle_precision`; `InvertedActionCache.tla`: `Soundness` | `src/snapshot.rs::Snapshot::write_to_path_atomic`, `src/cache.rs::FileHashCache::save`, `src/skr1.rs::Skr1Index::write_atomic`, `src/skr1.rs::write_tgr1_atomic` | `ax_fs_04_atomic_write_durability_no_temp_leak` |

---

## 5. Config & Global Seed Boundary Axioms (`AX-CFG-*`)

| Axiom ID | Boundary Guarantee | Formal Spec Dependency | Production Enforcement | Contract Test |
|---|---|---|---|---|
| `AX-CFG-01` | Config-affecting `--bazel-arg` fingerprinting preserves exact flag order (`-c opt -c dbg` != `-c dbg -c opt`), ignores non-semantic UI/lockfile flags, and mismatched fingerprints force fallback. | `InvertedActionCache.tla`: `prFlagsMatch`, `GuardFlagMismatch`, `Soundness` | `src/main.rs` (`index-skr1` `effective_flags_hash`), `src/tcb.rs::eval_skr1_raw`, `src/aquery.rs::InvertedActionIndex::evaluate_pr` | `ax_cfg_01_order_sensitive_bazel_arg_fingerprinting` |
| `AX-CFG-02` | `discover_default_seeds` recursively follows `.bazelrc` `import`/`try-import` with `%workspace%/`, tabs, inline `#` comments, absent `try-import` files, parent-traversal rejection, and cycle safety. | `MerkleDag.lean`: `NodePreimage.seed`, `encodeNode_injective`, `merkle_soundness`; `InvertedActionCache.tla`: `RawTrueImpactedAt`, `Soundness` | `src/bazel.rs::discover_default_seeds`, `src/hasher.rs::compute_seed_digest` | `ax_cfg_02_bazelrc_import_try_import_comments_tabs_absent_cycles` |
| `AX-CFG-03` | `MODULE.bazel` scanning (`discover_default_seeds` and `extract_module_bazel_paths`) handles recursive `include()` cycles, `#` comments containing apostrophes, and escaped quotes without losing or hallucinating paths. | `MerkleDag.lean`: `NodePreimage.seed`, `encodeNode_injective`, `merkle_soundness`; `InvertedActionCache.tla`: `Soundness`, `BarrierSoundness` | `src/bazel.rs::discover_default_seeds`, `src/mq_impact.rs::extract_module_bazel_paths` | `ax_cfg_03_module_bazel_include_comments_and_escapes` |
