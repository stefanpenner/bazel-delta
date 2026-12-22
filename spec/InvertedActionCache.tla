------------------------ MODULE InvertedActionCache ------------------------
EXTENDS Integers, FiniteSets, Sequences

(*
 * Hardened formal TLA+ specification of SKR1 (Skycache Reverse-index v1) +
 * `//pkg:all` package wildcard emission + Stale-Drift Widening + git-mq
 * policy barriers & test_suite expansion.
 *
 * Models ALL FOUR dependency layers AND realistic Bazel / git-mq failure modes:
 *   1. Actions (`source_file -> Action -> Output -> Target`, including:
 *      - C++ `discoversInputs()` pruning + optional `FEAT_DECLARED_OVERLAY`
 *      - `no-cache` actions
 *      - Transitive `build_test` through zero-action forwarding wrappers (`T_wrapper_bt`)
 *      - Manual zero-action `filegroup` barriers (`T_barrier_fg`, `mq-barrier`))
 *   2. Analysis FileDeps (`BUILD.bazel` / `.bzl`, including unindexed `MODULE.bazel` `.bzl`
 *      and `REPO.bazel` global root seed)
 *   3. Analysis ListingDeps (`glob()` dirs, including cross-package `glob(["**/*"])`)
 *   4. External Repo Deps (`MODULE.bazel.lock`, including unindexed Starlark-only repos)
 *   5. Realistic Bazel `//pkg:all` wildcard semantics: `//pkg:all` EXCLUDES `manual`
 *      targets (such as newly minted `T_manual_suite_new` inside a `test_suite`)!
 *
 * Every guard is parameterized as a CONSTANT so negative ablation runs prove
 * each guard is strictly necessary for `Soundness` and `BarrierSoundness`.
 *)

CONSTANTS
    UseAquerySkeleton,              \* TRUE: complete action skeleton (spawns + non-spawns)
    UseStaleDriftWidening,          \* TRUE: widen dirty actions on plain-M drift
    UseSkr1PkgWildcards,            \* TRUE: emit //pkg:all \cup SKR1 for BUILD/.bzl/glob/new_pkg
    GuardFlagMismatch,              \* TRUE: fallback when platform/flags differ from baseline
    GuardNoCacheActions,            \* TRUE: retain declared inputs for no-cache actions
    GuardDeclaredOverlay,           \* TRUE: fallback if stale drift hits discovering action w/o overlay
    GuardDriftFetch,                \* TRUE: fallback if git diff baseline..base fails
    GuardNonModifyDrift,            \* TRUE: fallback on any A/D drift (cross-pkg glob / includes)
    GuardUnmatchedExtRepo,          \* TRUE: fallback when changed ext repo has 0 SKR1 coverage
    GuardSuiteWildcards,            \* TRUE: fallback on wildcards when --include-suite is requested
    GuardManualBarrierBeforeFilter, \* TRUE: check mq-barrier BEFORE stripping manual targets
    GuardForwardingBuildTest,       \* TRUE: wire transitive build_test through alias/wrapper chains
    GuardRevisionAuth,              \* TRUE: fallback when baseline_sha/base_sha is unauthenticated (A25)
    GuardCumulativeBzlGlob,         \* TRUE: Added .bzl still runs ListingDeps + action seeding (A06/B05)
    GuardAncestorPkgSeed,           \* TRUE: new/deleted BUILD seeds nearest strict ancestor pkg (R2-#1)
    GuardPatchDowngradesOverlay,    \* TRUE: pruned scoped patch clears complete overlay certificate (R2-#6)
    GuardTypedRevisionMatch,        \* TRUE: require verified existing commit/tree ODB match (AX-GIT-08/09)
    GuardLiveCheckoutAlign,         \* TRUE: require checkoutCommit = requestedCommit for live MQ/graph (AX-GIT-07)
    GuardSnapshotSuppression        \* TRUE: require TrustedExact + clean + complete + matching scope to suppress deleted-glob fallback

\* ---------------------------------------------------------------------------
\* Workspace entities: packages, files, actions, and targets
\* ---------------------------------------------------------------------------

Packages == {"pkg_app", "pkg_gen", "pkg_nc", "pkg_new"}

Files == {
    "add_cc", "table_cc", "h1", "h2", "tpl", "nocache_src", "readme",
    "cargo_toml", "app_build", "defs_bzl", "new_glob_bzl", "unindexed_bzl", "repo_bazel",
    "new_pkg_build", "glob_file", "nonglob_file", "shadow_hdr", "extless_cfg",
    "cross_pkg_glob_file", "ext_repo_a", "ext_starlark_only"
}

Actions == {
    "A_tpl", "A_add_c", "A_add_l", "A_tbl_c", "A_tbl_l",
    "A_gen_c", "A_gen_l", "A_nc", "A_barrier_fg", "A_wrapper_bt"
}

\* Existing targets at M0 PLUS potential newly minted targets at PR time
ExistingTargets == {"T_add", "T_table", "T_gen", "T_nc", "T_barrier_fg", "T_wrapper_bt"}
NewTargets == {"T_app_new", "T_manual_suite_new", "T_gen_new", "T_brand_new_pkg"}
AllTargets == ExistingTargets \cup NewTargets

TargetPkg(t) ==
    CASE t \in {"T_add", "T_table", "T_app_new", "T_manual_suite_new",
                "T_barrier_fg", "T_wrapper_bt"} -> "pkg_app"
      [] t \in {"T_gen", "T_gen_new"}           -> "pkg_gen"
      [] t = "T_nc"                             -> "pkg_nc"
      [] t = "T_brand_new_pkg"                  -> "pkg_new"

\* Realistic Bazel tags: `manual` targets are EXCLUDED by `//pkg:all`!
IsManual(t) == t \in {"T_barrier_fg", "T_wrapper_bt", "T_manual_suite_new"}
IsMqBarrier(t) == t = "T_barrier_fg"
IsSuiteMember(t) == t \in {"T_wrapper_bt", "T_manual_suite_new"}

DiscoversInputs(a) == a \in {"A_add_c", "A_tbl_c"}
IsNoCache(a) == a = "A_nc"

ActionOutput(a) ==
    CASE a = "A_tpl"        -> "gen_cc"
      [] a = "A_add_c"      -> "add_o"
      [] a = "A_add_l"      -> "add_bin"
      [] a = "A_tbl_c"      -> "table_o"
      [] a = "A_tbl_l"      -> "table_bin"
      [] a = "A_gen_c"      -> "gen_o"
      [] a = "A_gen_l"      -> "gen_bin"
      [] a = "A_nc"         -> "nc_out"
      [] a = "A_barrier_fg" -> "barrier_out"
      [] a = "A_wrapper_bt" -> "wrapper_bt_out"

TargetLeafArtifact(t) ==
    CASE t = "T_add"        -> "add_bin"
      [] t = "T_table"      -> "table_bin"
      [] t = "T_gen"        -> "gen_bin"
      [] t = "T_nc"         -> "nc_out"
      [] t = "T_barrier_fg" -> "barrier_out"
      [] t = "T_wrapper_bt" -> "wrapper_bt_out"
      [] OTHER              -> "none"

DeclaredInputs(a) ==
    CASE a = "A_tpl"        -> {"tpl"}
      [] a = "A_add_c"      -> {"add_cc", "h1", "h2"}
      [] a = "A_add_l"      -> {"add_o"}
      [] a = "A_tbl_c"      -> {"table_cc", "h1", "h2"}
      [] a = "A_tbl_l"      -> {"table_o"}
      [] a = "A_gen_c"      -> {"gen_cc"}
      [] a = "A_gen_l"      -> {"gen_o"}
      [] a = "A_nc"         -> {"nocache_src"}
      [] a = "A_barrier_fg" -> {"cargo_toml"}
      [] a = "A_wrapper_bt" -> {"add_bin"}

MandatoryInputs(a) ==
    CASE a = "A_add_c" -> {"add_cc"}
      [] a = "A_tbl_c" -> {"table_cc"}
      [] OTHER         -> DeclaredInputs(a)

\* Layer 2 (SKR1 FileDependencies): `unindexed_bzl` is intentionally absent!
FileDepPkgs(f) ==
    CASE f = "app_build" -> {"pkg_app"}
      [] f = "defs_bzl"  -> {"pkg_gen"}
      [] OTHER           -> {}

FileDepTargets(f) ==
    CASE f = "app_build" -> {"T_add", "T_table", "T_wrapper_bt"}
      [] f = "defs_bzl"  -> {"T_gen"}
      [] OTHER           -> {}

\* Layer 3 (SKR1 ListingDependencies): glob() directories (including `new_glob_bzl` A06!)
ListingDepPkgs(f) ==
    CASE f \in {"glob_file", "new_glob_bzl"} -> {"pkg_gen"}
      [] OTHER                               -> {}

ListingDepTargets(f) ==
    CASE f \in {"glob_file", "new_glob_bzl"} -> {"T_gen"}
      [] OTHER                               -> {}

\* C++ -I include root table in SKR1 (extensionless `extless_cfg` covered too — A29!)
IncludeRootTargets(f) ==
    CASE f \in {"shadow_hdr", "extless_cfg"} -> {"T_add", "T_table", "T_wrapper_bt"}
      [] OTHER                               -> {}

\* Layer 4 (SKR1 ExtRepo table): `ext_starlark_only` has 0 SKR1 coverage!
ExtRepoTargets(f) ==
    CASE f = "ext_repo_a" -> {"T_add", "T_wrapper_bt"}
      [] OTHER            -> {}

\* Realistic Bazel `//pkg:all` expansion: EXCLUDES `manual` targets!
ExpandPatterns(concreteTargets, pkgWildcards) ==
    concreteTargets \cup { t \in AllTargets : TargetPkg(t) \in pkgWildcards /\ ~IsManual(t) }

\* ---------------------------------------------------------------------------
\* Helper: transitive forward closure over artifact DAG (depth 4 covers wrapper_bt)
\* ---------------------------------------------------------------------------

StepForward(S, actionInputs) ==
    S \cup { ActionOutput(a) : a \in { x \in Actions : (actionInputs[x] \cap S) # {} } }

ReachableArtifacts(seeds, actionInputs) ==
    LET s1 == StepForward(seeds, actionInputs)
        s2 == StepForward(s1, actionInputs)
        s3 == StepForward(s2, actionInputs)
        s4 == StepForward(s3, actionInputs)
    IN s4

ReachableActions(seeds, actionInputs) ==
    LET reached == ReachableArtifacts(seeds, actionInputs)
    IN { a \in Actions : (actionInputs[a] \cap reached) # {} }

ImpactedTargetsFromMap(seeds, actionInputs) ==
    LET reached == ReachableArtifacts(seeds, actionInputs)
    IN { t \in ExistingTargets : TargetLeafArtifact(t) \in reached }

\* ---------------------------------------------------------------------------
\* State variables
\* ---------------------------------------------------------------------------

VARIABLES
    phase,
    baseEpoch,          \* 0 (M0) or 1 (M1)
    indexEpoch,         \* 0 (M0) or 1 (M1 after incremental patch)
    overlayMode,        \* "none" | "partial_tbl_only" (A27!) | "complete"
    revisionAuth,       \* TRUE iff baseline_sha & base_sha are concrete non-empty SHAs (A25!)
    driftFetchFailed,   \* TRUE iff `git diff baseline..base` failed
    driftFiles,         \* files changed in M0..M1
    driftKind,          \* "none" | "M" | "A"
    addIncludesH2,      \* TRUE iff M1 added direct/transitive `#include "h2"`
    buildAddedDepOnTpl, \* TRUE iff M1 edited BUILD so T_add depends on gen_cc
    driftAddedCrossPkg, \* TRUE iff M1 added `cross_pkg_glob_file` matched by pkg_gen glob
    indexedDiscovered,  \* discovered non-mandatory inputs at indexEpoch
    prKind,             \* "M" | "A" | "D" | "LOCK"
    prFile,             \* file or external repo changed in PR
    prFlagsMatch,       \* TRUE iff PR flags/platform match baseline
    requestSuite,       \* TRUE iff caller passed `--include-suite //rbe:verify_matrix`
    usedZeroBazel,      \* TRUE iff resolved via SKR1 with 0 Bazel calls
    selectedConcrete,   \* concrete target labels emitted by SKR1/fallback
    selectedWildcards,  \* package wildcards (`//pkg:all`) emitted by SKR1
    barrierHit,         \* TRUE iff mq-barrier target was detected
    \* Typed Git object-existence, tree-SHA equivalence & workspace scope state (AX-GIT-07 .. AX-GIT-11)
    storedKind,         \* "commit" | "tree" | "invalid"
    storedObj,          \* "C0" | "C1" | "Squash" | "T0" | "T1" | "Missing" | "HEAD"
    storedScope,        \* "root" | "mobile" | "backend"
    requestedScope,     \* "root" | "mobile" | "backend"
    requestedCommit,    \* "C0" | "C1" | "Squash" | "Missing"
    checkoutCommit,     \* "C0" | "C1" | "Squash" | "Missing"
    availableObjects,   \* subset of {"C0","C1","Squash","T0","T1"} present in local Git ODB
    workspaceClean,     \* TRUE iff working tree clean (no dirty/untracked/assume-unchanged files)
    coverageComplete,   \* TRUE iff non-sparse complete checkout
    snapshotPartial,    \* TRUE iff partial --keep_going snapshot
    matchResult,        \* "Exact" | "Stale" | "Unavailable"
    suppressDeletion,   \* TRUE iff base snapshot is admitted to suppress deleted-glob fallback
    usedLiveGraph       \* TRUE iff live workspace graph was evaluated

vars == <<phase, baseEpoch, indexEpoch, overlayMode, revisionAuth, driftFetchFailed,
          driftFiles, driftKind, addIncludesH2, buildAddedDepOnTpl, driftAddedCrossPkg,
          indexedDiscovered, prKind, prFile, prFlagsMatch, requestSuite,
          usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
          storedKind, storedObj, storedScope, requestedScope, requestedCommit,
          checkoutCommit, availableObjects, workspaceClean, coverageComplete,
          snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

\* Ground-truth Git commit -> tree mapping (`C1` and `Squash` share tree `T1`, with `C1 # Squash`).
Commits == {"C0", "C1", "Squash"}
Trees == {"T0", "T1"}
TreeOf(c) ==
    CASE c = "C0"                  -> "T0"
      [] c \in {"C1", "Squash"}    -> "T1"
      [] OTHER                     -> "Unknown"

\* Observable ODB resolution (cannot observe `TreeOf(c)` when `c \notin availableObjects`).
StoredVerified ==
    \/ (storedKind = "commit" /\ storedObj \in (Commits \cap availableObjects)
        /\ TreeOf(storedObj) \in availableObjects)
    \/ (storedKind = "tree" /\ storedObj \in (Trees \cap availableObjects))

TargetVerified ==
    requestedCommit \in (Commits \cap availableObjects)
    /\ TreeOf(requestedCommit) \in availableObjects

IdentityCompatible ==
    /\ storedScope = requestedScope
    /\ (\/ (storedKind = "tree" /\ storedObj = TreeOf(requestedCommit))
        \/ (storedKind = "commit" /\ storedObj = requestedCommit))

ResolvedMatch ==
    IF GuardRevisionAuth /\ ~revisionAuth THEN
        "Unavailable"
    ELSE IF ~GuardTypedRevisionMatch THEN
        IF indexEpoch = baseEpoch /\ storedScope = requestedScope THEN "Exact" ELSE "Stale"
    ELSE IF ~StoredVerified \/ ~TargetVerified \/ storedScope # requestedScope THEN
        "Unavailable"
    ELSE IF IdentityCompatible THEN
        "Exact"
    ELSE
        "Stale"

CheckoutAligned ==
    checkoutCommit \in (Commits \cap availableObjects)
    /\ requestedCommit \in (Commits \cap availableObjects)
    /\ checkoutCommit = requestedCommit

ActionHasOverlay(a) ==
    CASE overlayMode \in {"complete", "false_complete_after_pruned_patch"} -> TRUE
      [] overlayMode = "partial_tbl_only" -> (a = "A_tbl_c")
      [] OTHER                            -> FALSE

ActualInputs(a) ==
    CASE a = "A_add_c" ->
            (IF addIncludesH2 THEN {"add_cc", "h1", "h2"} ELSE {"add_cc", "h1"})
            \cup (IF buildAddedDepOnTpl THEN {"gen_cc"} ELSE {})
      [] a = "A_tbl_c" -> {"table_cc", "h2"}
      [] a = "A_gen_c" -> {"gen_cc"} \cup (IF driftAddedCrossPkg THEN {"cross_pkg_glob_file"} ELSE {})
      [] OTHER         -> DeclaredInputs(a)

BaseIndexedInputs ==
    [a \in Actions |->
        IF UseAquerySkeleton THEN
            IF a = "A_wrapper_bt" /\ ~GuardForwardingBuildTest THEN {}
            ELSE IF DiscoversInputs(a) THEN MandatoryInputs(a) \cup indexedDiscovered[a]
            ELSE IF IsNoCache(a) THEN IF GuardNoCacheActions THEN DeclaredInputs(a) ELSE {}
            ELSE DeclaredInputs(a)
        ELSE
            IF DiscoversInputs(a) THEN indexedDiscovered[a] ELSE {}
    ]

DirtyDriftActions ==
    IF indexEpoch = baseEpoch THEN {}
    ELSE ReachableActions(driftFiles, BaseIndexedInputs)

EffectiveIndexedInputs ==
    [a \in Actions |->
        IF UseStaleDriftWidening /\ UseAquerySkeleton /\ ActionHasOverlay(a)
           /\ (a \in DirtyDriftActions)
           /\ ~(overlayMode = "false_complete_after_pruned_patch" /\ a = "A_add_c") THEN
            DeclaredInputs(a)
        ELSE
            BaseIndexedInputs[a]
    ]

\* Ground-truth impacted targets parameterized by PR inputs (usable in both actions and invariants)
RawTrueImpactedAt(kind, f, flagsOk) ==
    IF ~flagsOk \/ f \in {"repo_bazel", "unindexed_bzl"} THEN
        AllTargets
    ELSE IF kind = "LOCK" THEN
        IF f = "ext_repo_a" THEN {"T_add", "T_wrapper_bt"}
        ELSE AllTargets \* `ext_starlark_only` affects Starlark consumers
    ELSE IF f = "new_pkg_build" /\ kind = "A" THEN
        \* R2-#1: Adding a subpackage BUILD file inside `pkg_gen` creates `T_brand_new_pkg`
        \* AND shrinks parent recursive `glob(...)` on `T_gen`!
        {"T_brand_new_pkg", "T_gen"}
    ELSE IF f = "app_build" THEN
        {"T_add", "T_table", "T_app_new", "T_wrapper_bt", "T_manual_suite_new"}
    ELSE IF f = "defs_bzl" THEN
        {"T_gen", "T_gen_new"}
    ELSE IF f \in {"glob_file", "new_glob_bzl"} /\ kind \in {"A", "D"} THEN
        {"T_gen", "T_gen_new"}
    ELSE IF f = "nonglob_file" /\ kind \in {"A", "D"} THEN
        {}
    ELSE IF f \in {"shadow_hdr", "extless_cfg"} /\ kind \in {"A", "D"} THEN
        {"T_add", "T_table", "T_wrapper_bt"}
    ELSE
        ImpactedTargetsFromMap({f}, [a \in Actions |-> ActualInputs(a)])

RawTrueImpacted == RawTrueImpactedAt(prKind, prFile, prFlagsMatch)

TrueImpactedTargets ==
    { t \in RawTrueImpacted : ~IsManual(t) \/ (requestSuite /\ IsSuiteMember(t)) }

TrueBarrierHit ==
    \E t \in RawTrueImpacted : IsMqBarrier(t)

\* ---------------------------------------------------------------------------
\* Initial state
\* ---------------------------------------------------------------------------

Init ==
    /\ phase = "init"
    /\ baseEpoch = 0
    /\ indexEpoch = 0
    /\ overlayMode \in {"none", "partial_tbl_only", "complete"}
    /\ revisionAuth \in {TRUE, FALSE}
    /\ driftFetchFailed = FALSE
    /\ driftFiles = {}
    /\ driftKind = "none"
    /\ addIncludesH2 = FALSE
    /\ buildAddedDepOnTpl = FALSE
    /\ driftAddedCrossPkg = FALSE
    /\ indexedDiscovered = [a \in Actions |->
            CASE a = "A_add_c" -> {"h1"}
              [] a = "A_tbl_c" -> {"h2"}
              [] OTHER         -> {}]
    /\ prKind = "M"
    /\ prFile = "h1"
    /\ prFlagsMatch = TRUE
    /\ requestSuite = FALSE
    /\ usedZeroBazel = FALSE
    /\ selectedConcrete = {}
    /\ selectedWildcards = {}
    /\ barrierHit = FALSE
    /\ storedKind = "commit"
    /\ storedObj = "C0"
    /\ storedScope = "root"
    /\ requestedScope = "root"
    /\ requestedCommit = "C0"
    /\ checkoutCommit = "C0"
    /\ availableObjects = {"C0", "C1", "Squash", "T0", "T1"}
    /\ workspaceClean = TRUE
    /\ coverageComplete = TRUE
    /\ snapshotPartial = FALSE
    /\ matchResult = "Exact"
    /\ suppressDeletion = FALSE
    /\ usedLiveGraph = FALSE

\* ---------------------------------------------------------------------------
\* Transition 1: Main evolution between indexEpoch and PR base
\* ---------------------------------------------------------------------------

MainStaysAtM0 ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ UNCHANGED <<baseEpoch, indexEpoch, overlayMode, revisionAuth, driftFetchFailed,
                   driftFiles, driftKind, addIncludesH2, buildAddedDepOnTpl,
                   driftAddedCrossPkg, indexedDiscovered, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedObj, storedScope, requestedScope, requestedCommit,
                   checkoutCommit, availableObjects, workspaceClean, coverageComplete,
                   snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

MainDriftsDirectInclude ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "C1"
    /\ driftFiles' = {"add_cc"}
    /\ driftKind' = "M"
    /\ addIncludesH2' = TRUE
    /\ UNCHANGED <<indexEpoch, overlayMode, revisionAuth, driftFetchFailed, buildAddedDepOnTpl,
                   driftAddedCrossPkg, indexedDiscovered, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedObj, storedScope, requestedScope, availableObjects,
                   workspaceClean, coverageComplete, snapshotPartial, matchResult,
                   suppressDeletion, usedLiveGraph>>

MainDriftsTransitiveInclude ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "C1"
    /\ driftFiles' = {"h1"}
    /\ driftKind' = "M"
    /\ addIncludesH2' = TRUE
    /\ UNCHANGED <<indexEpoch, overlayMode, revisionAuth, driftFetchFailed, buildAddedDepOnTpl,
                   driftAddedCrossPkg, indexedDiscovered, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedObj, storedScope, requestedScope, availableObjects,
                   workspaceClean, coverageComplete, snapshotPartial, matchResult,
                   suppressDeletion, usedLiveGraph>>

MainDriftsStructural ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "C1"
    /\ driftFiles' = {"app_build"}
    /\ driftKind' = "M"
    /\ buildAddedDepOnTpl' = TRUE
    /\ UNCHANGED <<indexEpoch, overlayMode, revisionAuth, driftFetchFailed, addIncludesH2,
                   driftAddedCrossPkg, indexedDiscovered, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedObj, storedScope, requestedScope, availableObjects,
                   workspaceClean, coverageComplete, snapshotPartial, matchResult,
                   suppressDeletion, usedLiveGraph>>

MainDriftsAddCrossPkgGlob ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "C1"
    /\ driftFiles' = {"cross_pkg_glob_file"}
    /\ driftKind' = "A"
    /\ driftAddedCrossPkg' = TRUE
    /\ UNCHANGED <<indexEpoch, overlayMode, revisionAuth, driftFetchFailed, addIncludesH2,
                   buildAddedDepOnTpl, indexedDiscovered, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedObj, storedScope, requestedScope, availableObjects,
                   workspaceClean, coverageComplete, snapshotPartial, matchResult,
                   suppressDeletion, usedLiveGraph>>

MainDriftsFetchFailed ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "C1"
    /\ driftFetchFailed' = TRUE
    /\ driftFiles' = {}
    /\ driftKind' = "none"
    /\ addIncludesH2' = TRUE
    /\ UNCHANGED <<indexEpoch, overlayMode, revisionAuth, buildAddedDepOnTpl, driftAddedCrossPkg,
                   indexedDiscovered, prKind, prFile, prFlagsMatch, requestSuite,
                   usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedObj, storedScope, requestedScope, availableObjects,
                   workspaceClean, coverageComplete, snapshotPartial, matchResult,
                   suppressDeletion, usedLiveGraph>>

MainDriftsWithIncrementalPatch ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 1
    /\ storedObj' = "C1"
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "C1"
    /\ driftFiles' = {}
    /\ driftKind' = "none"
    /\ addIncludesH2' = TRUE
    /\ indexedDiscovered' = [indexedDiscovered EXCEPT !["A_add_c"] = {"h1", "h2"}]
    /\ UNCHANGED <<overlayMode, revisionAuth, driftFetchFailed, buildAddedDepOnTpl, driftAddedCrossPkg,
                   prKind, prFile, prFlagsMatch, requestSuite,
                   usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedScope, requestedScope, availableObjects, workspaceClean,
                   coverageComplete, snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

\* R2-#6: Patching an action from a pruned scoped index (missing h2) then drifting `add_cc`.
MainDriftsWithPrunedPatch ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 0
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "C1"
    /\ overlayMode' = IF GuardPatchDowngradesOverlay THEN "none"
                      ELSE IF overlayMode = "complete" THEN "false_complete_after_pruned_patch"
                      ELSE overlayMode
    /\ driftFiles' = {"add_cc"}
    /\ driftKind' = "M"
    /\ addIncludesH2' = TRUE
    /\ indexedDiscovered' = [indexedDiscovered EXCEPT !["A_add_c"] = {"h1"}]
    /\ UNCHANGED <<revisionAuth, driftFetchFailed, buildAddedDepOnTpl, driftAddedCrossPkg,
                   prKind, prFile, prFlagsMatch, requestSuite,
                   usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedKind, storedObj, storedScope, requestedScope, availableObjects,
                   workspaceClean, coverageComplete, snapshotPartial, matchResult,
                   suppressDeletion, usedLiveGraph>>

\* AX-GIT-09 (a): Opt-in tree-addressed baseline `T1` reused across squash-merge `Squash` (TreeOf[Squash] = T1).
MainSquashSameTree ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 1
    /\ storedKind' = "tree"
    /\ storedObj' = "T1"
    /\ requestedCommit' = "Squash"
    /\ checkoutCommit' = "Squash"
    /\ addIncludesH2' = TRUE
    /\ indexedDiscovered' = [indexedDiscovered EXCEPT !["A_add_c"] = {"h1", "h2"}]
    /\ UNCHANGED <<overlayMode, revisionAuth, driftFetchFailed, driftFiles, driftKind,
                   buildAddedDepOnTpl, driftAddedCrossPkg, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedScope, requestedScope, availableObjects, workspaceClean, coverageComplete,
                   snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

\* AX-GIT-09 (b): Depth-1 clone evicts ephemeral commit `C1` while retaining `Squash` + `T1`:
\* tree-addressed `T1` hits Exact; commit-addressed `C1` fails closed as Unavailable!
MainEvictEphemeralCommitKeepTree ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 1
    /\ \E kind \in {"tree", "commit"} :
        /\ storedKind' = kind
        /\ storedObj' = IF kind = "tree" THEN "T1" ELSE "C1"
    /\ requestedCommit' = "Squash"
    /\ checkoutCommit' = "Squash"
    /\ availableObjects' = {"Squash", "T1"}
    /\ addIncludesH2' = TRUE
    /\ indexedDiscovered' = [indexedDiscovered EXCEPT !["A_add_c"] = {"h1", "h2"}]
    /\ UNCHANGED <<overlayMode, revisionAuth, driftFetchFailed, driftFiles, driftKind,
                   buildAddedDepOnTpl, driftAddedCrossPkg, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedScope, requestedScope, workspaceClean, coverageComplete, snapshotPartial,
                   matchResult, suppressDeletion, usedLiveGraph>>

\* AX-GIT-09 (c): Available stored tree `T0` vs available target tree `T1` -> Stale tree drift!
MainDifferentAvailableTrees ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 0
    /\ storedKind' = "tree"
    /\ storedObj' = "T0"
    /\ requestedCommit' = "Squash"
    /\ checkoutCommit' = "Squash"
    /\ driftFiles' = {"add_cc"}
    /\ driftKind' = "M"
    /\ addIncludesH2' = TRUE
    /\ UNCHANGED <<overlayMode, revisionAuth, driftFetchFailed, buildAddedDepOnTpl,
                   driftAddedCrossPkg, indexedDiscovered, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedScope, requestedScope, availableObjects, workspaceClean, coverageComplete,
                   snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

\* AX-GIT-08 / shallow stale tree: stored tree `T0` evicted from shallow clone -> Unavailable!
MainEvictStoredTree ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 0
    /\ storedKind' = "tree"
    /\ storedObj' = "T0"
    /\ requestedCommit' = "Squash"
    /\ checkoutCommit' = "Squash"
    /\ availableObjects' = {"Squash", "T1"}
    /\ addIncludesH2' = TRUE
    /\ UNCHANGED <<overlayMode, revisionAuth, driftFetchFailed, driftFiles, driftKind,
                   buildAddedDepOnTpl, driftAddedCrossPkg, indexedDiscovered, prKind, prFile,
                   prFlagsMatch, requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards,
                   barrierHit, storedScope, requestedScope, workspaceClean, coverageComplete,
                   snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

\* AX-GIT-08: Non-canonical symbolic `"HEAD"` or nonexistent OID stored -> Unavailable!
MainInvalidStoredIdentity ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ \E bad \in {"HEAD", "Missing"} :
        /\ storedKind' = IF bad = "HEAD" THEN "invalid" ELSE "commit"
        /\ storedObj' = bad
    /\ UNCHANGED <<baseEpoch, indexEpoch, overlayMode, revisionAuth, driftFetchFailed,
                   driftFiles, driftKind, addIncludesH2, buildAddedDepOnTpl, driftAddedCrossPkg,
                   indexedDiscovered, prKind, prFile, prFlagsMatch, requestSuite, usedZeroBazel,
                   selectedConcrete, selectedWildcards, barrierHit, storedScope, requestedScope,
                   requestedCommit, checkoutCommit, availableObjects, workspaceClean,
                   coverageComplete, snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

\* AX-GIT-07: Distinct commits `C1` and `Squash` share tree `T1`, but checkout != requestedCommit!
MainCheckoutMismatchSameTree ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 1
    /\ storedKind' = "tree"
    /\ storedObj' = "T1"
    /\ requestedCommit' = "C1"
    /\ checkoutCommit' = "Squash"
    /\ addIncludesH2' = TRUE
    /\ indexedDiscovered' = [indexedDiscovered EXCEPT !["A_add_c"] = {"h1", "h2"}]
    /\ UNCHANGED <<overlayMode, revisionAuth, driftFetchFailed, driftFiles, driftKind,
                   buildAddedDepOnTpl, driftAddedCrossPkg, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   storedScope, requestedScope, availableObjects, workspaceClean, coverageComplete,
                   snapshotPartial, matchResult, suppressDeletion, usedLiveGraph>>

\* AX-GIT-11: Sibling nested workspaces (`mobile` vs `backend`) sharing identical tree `T1` -> NOT Exact!
MainCrossWorkspaceCollision ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ baseEpoch' = 1
    /\ indexEpoch' = 1
    /\ storedKind' = "tree"
    /\ storedObj' = "T1"
    /\ storedScope' = "mobile"
    /\ requestedScope' = "backend"
    /\ requestedCommit' = "Squash"
    /\ checkoutCommit' = "Squash"
    /\ addIncludesH2' = TRUE
    /\ indexedDiscovered' = [indexedDiscovered EXCEPT !["A_add_c"] = {"h1", "h2"}]
    /\ UNCHANGED <<overlayMode, revisionAuth, driftFetchFailed, driftFiles, driftKind,
                   buildAddedDepOnTpl, driftAddedCrossPkg, prKind, prFile, prFlagsMatch,
                   requestSuite, usedZeroBazel, selectedConcrete, selectedWildcards, barrierHit,
                   availableObjects, workspaceClean, coverageComplete, snapshotPartial,
                   matchResult, suppressDeletion, usedLiveGraph>>

\* AX-GIT-10 / AX-QUERY-04: Dirty, sparse, or partial `--keep_going` baseline cannot suppress deletion fallback!
MainSparseOrPartialGeneration ==
    /\ phase = "init"
    /\ phase' = "main_moved"
    /\ \E mode \in {"dirty", "sparse", "partial"} :
        /\ workspaceClean' = (mode # "dirty")
        /\ coverageComplete' = (mode # "sparse")
        /\ snapshotPartial' = (mode = "partial")
    /\ UNCHANGED <<baseEpoch, indexEpoch, overlayMode, revisionAuth, driftFetchFailed,
                   driftFiles, driftKind, addIncludesH2, buildAddedDepOnTpl, driftAddedCrossPkg,
                   indexedDiscovered, prKind, prFile, prFlagsMatch, requestSuite, usedZeroBazel,
                   selectedConcrete, selectedWildcards, barrierHit, storedKind, storedObj,
                   storedScope, requestedScope, requestedCommit, checkoutCommit, availableObjects,
                   matchResult, suppressDeletion, usedLiveGraph>>

\* Independent head-checkout Bazel query graph (P0-24: does NOT call `RawTrueImpactedAt` or `ActualInputs`!).
HeadQueryInputs(a) ==
    CASE a = "A_add_c" -> DeclaredInputs("A_add_c") \cup (IF buildAddedDepOnTpl THEN {"gen_cc"} ELSE {})
      [] a = "A_gen_c" -> DeclaredInputs("A_gen_c") \cup (IF driftAddedCrossPkg THEN {"cross_pkg_glob_file"} ELSE {})
      [] OTHER         -> DeclaredInputs(a)

\* Independent Bazel fallback reachability model with CAUSAL deleted-glob suppression (P0-24, P0-25):
\* - If a deleted `glob_file` is absent from the head graph and `suppressDel` is TRUE, fallback
\*   relies on the base snapshot diff (which ONLY detects the delta if the snapshot truly matches
\*   the base revision, scope, flags, cleanliness, completeness, and non-partiality!).
FallbackReached(kind, f, flagsOk, suppressDel, snapshotAccurate) ==
    IF ~flagsOk \/ f \in {"repo_bazel", "unindexed_bzl"} THEN
        AllTargets
    ELSE IF kind = "LOCK" THEN
        IF ExtRepoTargets(f) # {} THEN ExtRepoTargets(f) ELSE AllTargets
    ELSE IF f = "new_pkg_build" /\ kind = "A" THEN
        IF GuardAncestorPkgSeed THEN {"T_brand_new_pkg", "T_gen"} ELSE {"T_brand_new_pkg"}
    ELSE IF f = "app_build" THEN
        {"T_add", "T_table", "T_app_new", "T_wrapper_bt", "T_manual_suite_new"}
    ELSE IF f = "defs_bzl" THEN
        {"T_gen", "T_gen_new"}
    ELSE IF f = "glob_file" /\ kind = "D" THEN
        IF suppressDel THEN
            IF snapshotAccurate THEN {"T_gen", "T_gen_new"} ELSE {}
        ELSE
            ListingDepTargets(f) \cup {"T_gen_new"}
    ELSE IF f \in {"glob_file", "new_glob_bzl"} /\ kind \in {"A", "D"} THEN
        ListingDepTargets(f) \cup {"T_gen_new"}
    ELSE IF f \in {"shadow_hdr", "extless_cfg"} /\ kind \in {"A", "D"} THEN
        IncludeRootTargets(f)
    ELSE
        ImpactedTargetsFromMap({f}, [a \in Actions |-> HeadQueryInputs(a)])

\* ---------------------------------------------------------------------------
\* Transition 2: Evaluate PR using SKR1 (0 Bazel calls) or fallback
\* ---------------------------------------------------------------------------

ValidPrPair(kind, f) ==
    \/ (kind = "LOCK" /\ f \in {"ext_repo_a", "ext_starlark_only"})
    \/ (kind = "A" /\ f \in {"new_pkg_build", "glob_file", "new_glob_bzl", "nonglob_file", "shadow_hdr", "extless_cfg"})
    \/ (kind = "D" /\ f \in {"glob_file", "nonglob_file", "shadow_hdr", "extless_cfg"})
    \/ (kind = "T" /\ f = "cargo_toml")
    \/ (kind = "M" /\ f \in {"add_cc", "table_cc", "h1", "h2", "tpl", "nocache_src",
                             "readme", "cargo_toml", "app_build", "defs_bzl",
                             "unindexed_bzl", "repo_bazel", "cross_pkg_glob_file"})

DriftIsSafeForSkr1 ==
    /\ (~GuardDriftFetch \/ ~driftFetchFailed)
    /\ (~GuardNonModifyDrift \/ driftKind \in {"none", "M"})
    /\ (driftFiles \cap {"app_build", "defs_bzl"}) = {}
    /\ (~GuardDeclaredOverlay
        \/ (\A a \in DirtyDriftActions : DiscoversInputs(a) => ActionHasOverlay(a)))

EvaluatePR ==
    /\ phase = "main_moved"
    /\ \E kind \in {"M", "A", "D", "T", "LOCK"},
          f \in Files,
          flagsOk \in {TRUE, FALSE},
          reqSuite \in {TRUE, FALSE} :
        /\ ValidPrPair(kind, f)
        /\ LET mRes == ResolvedMatch
               revPass == (~GuardRevisionAuth \/ revisionAuth) /\ (mRes # "Unavailable")
               epochOk == (mRes = "Exact")
                          \/ (mRes = "Stale" /\ UseStaleDriftWidening /\ DriftIsSafeForSkr1)
               flagsPass == ~GuardFlagMismatch \/ flagsOk
               extRepoPass == ~(kind = "LOCK" /\ GuardUnmatchedExtRepo /\ ExtRepoTargets(f) = {})
               bzlPass == ~(f = "unindexed_bzl")
               checkoutPass == ~GuardLiveCheckoutAlign \/ CheckoutAligned
               \* Cumulative 4-layer seeding (A06/B05: NEVER skip action or listing layers!)
               skr1RawConcrete ==
                   IF f = "repo_bazel" THEN
                       AllTargets
                   ELSE IF kind = "LOCK" THEN
                       ExtRepoTargets(f)
                   ELSE
                       ImpactedTargetsFromMap({f}, EffectiveIndexedInputs)
                       \cup FileDepTargets(f)
                       \cup (IF kind \in {"A", "D", "T"} /\ (GuardCumulativeBzlGlob \/ f # "new_glob_bzl")
                             THEN ListingDepTargets(f) \cup IncludeRootTargets(f)
                             ELSE {})
               skr1Wildcards ==
                   IF f = "repo_bazel" THEN
                       {}
                   ELSE IF f = "new_pkg_build" /\ kind = "A" THEN
                       IF GuardAncestorPkgSeed THEN {"pkg_new", "pkg_gen"} ELSE {"pkg_new"}
                   ELSE
                       FileDepPkgs(f)
                       \cup (IF kind \in {"A", "D", "T"} /\ (GuardCumulativeBzlGlob \/ f # "new_glob_bzl")
                             THEN ListingDepPkgs(f)
                             ELSE {})
               suiteWildcardPass == ~(GuardSuiteWildcards /\ reqSuite /\ skr1Wildcards # {})
               canUseSkr1 ==
                   /\ revPass
                   /\ epochOk
                   /\ flagsPass
                   /\ extRepoPass
                   /\ bzlPass
                   /\ suiteWildcardPass
                   /\ checkoutPass
                   /\ workspaceClean
                   /\ coverageComplete
                   /\ ~snapshotPartial
                   /\ (UseSkr1PkgWildcards
                       \/ (kind = "M" /\ f \notin {"app_build", "defs_bzl"}))
               snapAccurate ==
                   revisionAuth /\ StoredVerified /\ TargetVerified /\ IdentityCompatible
                   /\ workspaceClean /\ coverageComplete /\ ~snapshotPartial /\ flagsOk
               snapTrusted ==
                   IF GuardSnapshotSuppression THEN
                       mRes = "Exact" /\ workspaceClean /\ coverageComplete
                       /\ ~snapshotPartial /\ flagsOk
                   ELSE
                       TRUE
               liveAllowed == ~canUseSkr1 /\ checkoutPass
               filteredConcrete ==
                   { t \in skr1RawConcrete : ~IsManual(t) \/ (reqSuite /\ IsSuiteMember(t)) }
               fallbackRaw ==
                   IF checkoutPass THEN FallbackReached(kind, f, flagsOk, snapTrusted, snapAccurate)
                   ELSE AllTargets
               fallbackFiltered ==
                   { t \in fallbackRaw : ~IsManual(t) \/ (reqSuite /\ IsSuiteMember(t)) }
               detectedBarrier ==
                   IF canUseSkr1 THEN
                       IF GuardManualBarrierBeforeFilter THEN
                           \E t \in skr1RawConcrete : IsMqBarrier(t)
                       ELSE
                           \E t \in filteredConcrete : IsMqBarrier(t)
                   ELSE
                       \E t \in fallbackRaw : IsMqBarrier(t)
           IN
               /\ phase' = "pr_evaluated"
               /\ prKind' = kind
               /\ prFile' = f
               /\ prFlagsMatch' = flagsOk
               /\ requestSuite' = reqSuite
               /\ usedZeroBazel' = canUseSkr1
               /\ selectedConcrete' = IF canUseSkr1 THEN filteredConcrete ELSE fallbackFiltered
               /\ selectedWildcards' = IF canUseSkr1 THEN skr1Wildcards ELSE {}
               /\ barrierHit' = detectedBarrier
               /\ matchResult' = mRes
               /\ suppressDeletion' = snapTrusted
               /\ usedLiveGraph' = liveAllowed
               /\ UNCHANGED <<baseEpoch, indexEpoch, overlayMode, revisionAuth, driftFetchFailed,
                              driftFiles, driftKind, addIncludesH2, buildAddedDepOnTpl,
                              driftAddedCrossPkg, indexedDiscovered, storedKind, storedObj,
                              storedScope, requestedScope, requestedCommit, checkoutCommit,
                              availableObjects, workspaceClean, coverageComplete, snapshotPartial>>

Stutter ==
    /\ phase = "pr_evaluated"
    /\ UNCHANGED vars

Next ==
    \/ MainStaysAtM0
    \/ MainDriftsDirectInclude
    \/ MainDriftsTransitiveInclude
    \/ MainDriftsStructural
    \/ MainDriftsAddCrossPkgGlob
    \/ MainDriftsFetchFailed
    \/ MainDriftsWithIncrementalPatch
    \/ MainDriftsWithPrunedPatch
    \/ MainSquashSameTree
    \/ MainEvictEphemeralCommitKeepTree
    \/ MainDifferentAvailableTrees
    \/ MainEvictStoredTree
    \/ MainInvalidStoredIdentity
    \/ MainCheckoutMismatchSameTree
    \/ MainCrossWorkspaceCollision
    \/ MainSparseOrPartialGeneration
    \/ EvaluatePR
    \/ Stutter

Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* Invariants
\* ---------------------------------------------------------------------------

EffectiveSelected == ExpandPatterns(selectedConcrete, selectedWildcards)

\* 1. Zero false negatives across EVERY reachable state (existing, manual suite, AND newly minted!)
Soundness ==
    phase = "pr_evaluated" => (TrueImpactedTargets \subseteq EffectiveSelected)

\* 2. Manual zero-action mq-barrier targets are NEVER bypassed!
BarrierSoundness ==
    phase = "pr_evaluated" => (TrueBarrierHit => barrierHit)

\* 3. Missing OR partial declared overlay on discovering drift action MUST fail closed (A27)
DeclaredOverlayGuardInv ==
    (phase = "pr_evaluated"
     /\ (\E a \in DirtyDriftActions : DiscoversInputs(a) /\ ~ActionHasOverlay(a)))
    => ~usedZeroBazel

\* 3b. Unauthenticated revision identity MUST fail closed (A25)
RevisionAuthGuardInv ==
    (phase = "pr_evaluated" /\ ~revisionAuth) => ~usedZeroBazel

\* 4. Failed git drift diff MUST fail closed
FailClosedDriftFetchInv ==
    (phase = "pr_evaluated" /\ driftFetchFailed) => ~usedZeroBazel

\* 5. Action-level C++ header pruning on fresh M0
HeaderPruningPrecision ==
    (phase = "pr_evaluated" /\ revisionAuth /\ matchResult = "Exact" /\ CheckoutAligned
     /\ workspaceClean /\ coverageComplete /\ ~snapshotPartial
     /\ baseEpoch = 0 /\ prKind = "M" /\ prFile = "h1" /\ prFlagsMatch)
    => (usedZeroBazel /\ ("T_add" \in EffectiveSelected) /\ ("T_table" \notin EffectiveSelected))

\* 6. Zero-Bazel BUILD / .bzl / glob() / new_glob_bzl / extless_cfg / new_pkg / lockfile precision!
ZeroBazelAllCases ==
    (phase = "pr_evaluated" /\ revisionAuth /\ matchResult = "Exact" /\ CheckoutAligned
     /\ workspaceClean /\ coverageComplete /\ ~snapshotPartial
     /\ baseEpoch = indexEpoch /\ prFlagsMatch /\ ~requestSuite
     /\ prFile \notin {"unindexed_bzl", "ext_starlark_only"})
    => (/\ usedZeroBazel
        /\ (prFile = "nonglob_file" => EffectiveSelected = {})
        /\ (prFile = "readme" => EffectiveSelected = {})
        /\ (prFile = "ext_repo_a" => EffectiveSelected = {"T_add"})
        /\ (prFile = "new_pkg_build" => ("T_brand_new_pkg" \in EffectiveSelected /\ "T_gen" \in EffectiveSelected))
        /\ (prFile = "defs_bzl" => ("T_gen_new" \in EffectiveSelected /\ "T_add" \notin EffectiveSelected))
        /\ (prFile = "app_build" => ("T_app_new" \in EffectiveSelected /\ "T_gen" \notin EffectiveSelected))
        /\ (prFile = "glob_file" => ("T_gen_new" \in EffectiveSelected /\ "T_add" \notin EffectiveSelected))
        /\ (prFile = "new_glob_bzl" => ("T_gen_new" \in EffectiveSelected /\ "T_add" \notin EffectiveSelected))
        /\ (prFile = "extless_cfg" => ("T_add" \in EffectiveSelected /\ "T_table" \in EffectiveSelected)))

\* 7. Stale-Drift Widening catches direct & transitive #include drift when overlay covers dirty action
StaleDriftWideningWorks ==
    (phase = "pr_evaluated" /\ revisionAuth /\ matchResult = "Stale" /\ CheckoutAligned
     /\ workspaceClean /\ coverageComplete /\ ~snapshotPartial
     /\ baseEpoch = 1 /\ indexEpoch = 0 /\ overlayMode = "complete"
     /\ driftFiles \in {{"add_cc"}, {"h1"}} /\ prFlagsMatch /\ ~requestSuite
     /\ prFile \notin {"unindexed_bzl", "ext_starlark_only"})
    => (/\ usedZeroBazel
        /\ (prFile = "h2" => ("T_add" \in EffectiveSelected /\ "T_table" \in EffectiveSelected))
        /\ (prFile = "h1" => ("T_add" \in EffectiveSelected /\ "T_table" \notin EffectiveSelected)))

\* 8. Structural drift & non-modify drift on main MUST force fallback
StructuralDriftFallsBack ==
    (phase = "pr_evaluated" /\ (("app_build" \in driftFiles) \/ driftKind = "A"))
    => ~usedZeroBazel

\* 9. Typed Git object existence, tree-SHA equivalence & checkout alignment invariants (AX-GIT-07..10)
ExactSound ==
    (phase = "pr_evaluated" /\ matchResult = "Exact")
    => (revisionAuth /\ TargetVerified /\ StoredVerified /\ IdentityCompatible)

MissingCommitFailsClosed ==
    (phase = "pr_evaluated" /\ storedKind = "commit" /\ storedObj \notin availableObjects)
    => (matchResult = "Unavailable" /\ ~usedZeroBazel /\ ~suppressDeletion)

LiveAlignment ==
    (phase = "pr_evaluated" /\ usedLiveGraph) => CheckoutAligned

SnapshotSuppressionSafe ==
    (phase = "pr_evaluated" /\ suppressDeletion)
    => (matchResult = "Exact" /\ storedScope = requestedScope
        /\ workspaceClean /\ coverageComplete /\ ~snapshotPartial /\ prFlagsMatch)

CrossWorkspaceIsolated ==
    (phase = "pr_evaluated" /\ storedScope # requestedScope)
    => (matchResult = "Unavailable" /\ ~usedZeroBazel /\ ~suppressDeletion)

StaleAdmissionSafe ==
    (phase = "pr_evaluated" /\ usedZeroBazel /\ matchResult = "Stale")
    => (DriftIsSafeForSkr1 /\ ~driftFetchFailed)

UnavailableFailsClosed ==
    (phase = "pr_evaluated" /\ matchResult = "Unavailable")
    => (~usedZeroBazel /\ ~suppressDeletion)

\* Positive precision invariants: opt-in tree-SHA baseline hits Exact across squash-merge AND
\* after ephemeral commit eviction (proving we don't trivially pass safety by always falling back!).
TreeReuseWorks ==
    (phase = "pr_evaluated" /\ revisionAuth /\ storedKind = "tree" /\ storedObj = "T1"
     /\ storedScope = requestedScope
     /\ requestedCommit = "Squash" /\ checkoutCommit = "Squash"
     /\ "Squash" \in availableObjects /\ "T1" \in availableObjects /\ "C1" \notin availableObjects
     /\ workspaceClean /\ coverageComplete /\ ~snapshotPartial
     /\ prFlagsMatch /\ ~requestSuite /\ prFile = "h2")
    => (matchResult = "Exact" /\ usedZeroBazel /\ suppressDeletion /\ ("T_add" \in EffectiveSelected))

SquashSameTreeReuseWorks ==
    (phase = "pr_evaluated" /\ revisionAuth /\ storedKind = "tree" /\ storedObj = "T1"
     /\ storedScope = requestedScope
     /\ requestedCommit = "Squash" /\ checkoutCommit = "Squash"
     /\ workspaceClean /\ coverageComplete /\ ~snapshotPartial
     /\ prFlagsMatch /\ ~requestSuite /\ prFile = "readme")
    => (matchResult = "Exact" /\ usedZeroBazel /\ EffectiveSelected = {})

=============================================================================
