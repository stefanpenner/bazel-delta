---- MODULE InvertedActionCache_TTrace_1797967667 ----
EXTENDS Sequences, InvertedActionCache, TLCExt, Toolbox, Naturals, TLC

_expression ==
    LET InvertedActionCache_TEExpression == INSTANCE InvertedActionCache_TEExpression
    IN InvertedActionCache_TEExpression!expression
----

_trace ==
    LET InvertedActionCache_TETrace == INSTANCE InvertedActionCache_TETrace
    IN InvertedActionCache_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        selectedConcrete = ({})
        /\
        matchResult = ("Stale")
        /\
        revisionAuth = (TRUE)
        /\
        indexEpoch = (1)
        /\
        suppressDeletion = (FALSE)
        /\
        buildAddedDepOnTpl = (FALSE)
        /\
        barrierHit = (FALSE)
        /\
        workspaceClean = (TRUE)
        /\
        checkoutCommit = ("Squash")
        /\
        prFile = ("readme")
        /\
        requestedScope = ("backend")
        /\
        driftKind = ("none")
        /\
        usedLiveGraph = (FALSE)
        /\
        driftFetchFailed = (FALSE)
        /\
        indexedDiscovered = ([A_tpl |-> {}, A_add_c |-> {"h1", "h2"}, A_add_l |-> {}, A_tbl_c |-> {"h2"}, A_tbl_l |-> {}, A_gen_c |-> {}, A_gen_l |-> {}, A_nc |-> {}, A_barrier_fg |-> {}, A_wrapper_bt |-> {}])
        /\
        driftAddedCrossPkg = (FALSE)
        /\
        storedScope = ("mobile")
        /\
        phase = ("pr_evaluated")
        /\
        requestedCommit = ("Squash")
        /\
        coverageComplete = (TRUE)
        /\
        snapshotPartial = (FALSE)
        /\
        requestSuite = (FALSE)
        /\
        availableObjects = ({"C0", "C1", "Squash", "T0", "T1"})
        /\
        overlayMode = ("complete")
        /\
        driftFiles = ({})
        /\
        addIncludesH2 = (TRUE)
        /\
        storedKind = ("tree")
        /\
        baseEpoch = (1)
        /\
        storedObj = ("T1")
        /\
        selectedWildcards = ({})
        /\
        usedZeroBazel = (TRUE)
        /\
        prKind = ("M")
        /\
        prFlagsMatch = (TRUE)
    )
----

_init ==
    /\ phase = _TETrace[1].phase
    /\ indexEpoch = _TETrace[1].indexEpoch
    /\ buildAddedDepOnTpl = _TETrace[1].buildAddedDepOnTpl
    /\ selectedConcrete = _TETrace[1].selectedConcrete
    /\ requestSuite = _TETrace[1].requestSuite
    /\ prFlagsMatch = _TETrace[1].prFlagsMatch
    /\ selectedWildcards = _TETrace[1].selectedWildcards
    /\ barrierHit = _TETrace[1].barrierHit
    /\ availableObjects = _TETrace[1].availableObjects
    /\ driftAddedCrossPkg = _TETrace[1].driftAddedCrossPkg
    /\ snapshotPartial = _TETrace[1].snapshotPartial
    /\ driftFiles = _TETrace[1].driftFiles
    /\ overlayMode = _TETrace[1].overlayMode
    /\ requestedScope = _TETrace[1].requestedScope
    /\ suppressDeletion = _TETrace[1].suppressDeletion
    /\ driftKind = _TETrace[1].driftKind
    /\ addIncludesH2 = _TETrace[1].addIncludesH2
    /\ usedLiveGraph = _TETrace[1].usedLiveGraph
    /\ revisionAuth = _TETrace[1].revisionAuth
    /\ checkoutCommit = _TETrace[1].checkoutCommit
    /\ coverageComplete = _TETrace[1].coverageComplete
    /\ storedScope = _TETrace[1].storedScope
    /\ baseEpoch = _TETrace[1].baseEpoch
    /\ usedZeroBazel = _TETrace[1].usedZeroBazel
    /\ storedKind = _TETrace[1].storedKind
    /\ prFile = _TETrace[1].prFile
    /\ prKind = _TETrace[1].prKind
    /\ workspaceClean = _TETrace[1].workspaceClean
    /\ matchResult = _TETrace[1].matchResult
    /\ driftFetchFailed = _TETrace[1].driftFetchFailed
    /\ requestedCommit = _TETrace[1].requestedCommit
    /\ storedObj = _TETrace[1].storedObj
    /\ indexedDiscovered = _TETrace[1].indexedDiscovered
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ phase  = _TETrace[i].phase
        /\ phase' = _TETrace[j].phase
        /\ indexEpoch  = _TETrace[i].indexEpoch
        /\ indexEpoch' = _TETrace[j].indexEpoch
        /\ buildAddedDepOnTpl  = _TETrace[i].buildAddedDepOnTpl
        /\ buildAddedDepOnTpl' = _TETrace[j].buildAddedDepOnTpl
        /\ selectedConcrete  = _TETrace[i].selectedConcrete
        /\ selectedConcrete' = _TETrace[j].selectedConcrete
        /\ requestSuite  = _TETrace[i].requestSuite
        /\ requestSuite' = _TETrace[j].requestSuite
        /\ prFlagsMatch  = _TETrace[i].prFlagsMatch
        /\ prFlagsMatch' = _TETrace[j].prFlagsMatch
        /\ selectedWildcards  = _TETrace[i].selectedWildcards
        /\ selectedWildcards' = _TETrace[j].selectedWildcards
        /\ barrierHit  = _TETrace[i].barrierHit
        /\ barrierHit' = _TETrace[j].barrierHit
        /\ availableObjects  = _TETrace[i].availableObjects
        /\ availableObjects' = _TETrace[j].availableObjects
        /\ driftAddedCrossPkg  = _TETrace[i].driftAddedCrossPkg
        /\ driftAddedCrossPkg' = _TETrace[j].driftAddedCrossPkg
        /\ snapshotPartial  = _TETrace[i].snapshotPartial
        /\ snapshotPartial' = _TETrace[j].snapshotPartial
        /\ driftFiles  = _TETrace[i].driftFiles
        /\ driftFiles' = _TETrace[j].driftFiles
        /\ overlayMode  = _TETrace[i].overlayMode
        /\ overlayMode' = _TETrace[j].overlayMode
        /\ requestedScope  = _TETrace[i].requestedScope
        /\ requestedScope' = _TETrace[j].requestedScope
        /\ suppressDeletion  = _TETrace[i].suppressDeletion
        /\ suppressDeletion' = _TETrace[j].suppressDeletion
        /\ driftKind  = _TETrace[i].driftKind
        /\ driftKind' = _TETrace[j].driftKind
        /\ addIncludesH2  = _TETrace[i].addIncludesH2
        /\ addIncludesH2' = _TETrace[j].addIncludesH2
        /\ usedLiveGraph  = _TETrace[i].usedLiveGraph
        /\ usedLiveGraph' = _TETrace[j].usedLiveGraph
        /\ revisionAuth  = _TETrace[i].revisionAuth
        /\ revisionAuth' = _TETrace[j].revisionAuth
        /\ checkoutCommit  = _TETrace[i].checkoutCommit
        /\ checkoutCommit' = _TETrace[j].checkoutCommit
        /\ coverageComplete  = _TETrace[i].coverageComplete
        /\ coverageComplete' = _TETrace[j].coverageComplete
        /\ storedScope  = _TETrace[i].storedScope
        /\ storedScope' = _TETrace[j].storedScope
        /\ baseEpoch  = _TETrace[i].baseEpoch
        /\ baseEpoch' = _TETrace[j].baseEpoch
        /\ usedZeroBazel  = _TETrace[i].usedZeroBazel
        /\ usedZeroBazel' = _TETrace[j].usedZeroBazel
        /\ storedKind  = _TETrace[i].storedKind
        /\ storedKind' = _TETrace[j].storedKind
        /\ prFile  = _TETrace[i].prFile
        /\ prFile' = _TETrace[j].prFile
        /\ prKind  = _TETrace[i].prKind
        /\ prKind' = _TETrace[j].prKind
        /\ workspaceClean  = _TETrace[i].workspaceClean
        /\ workspaceClean' = _TETrace[j].workspaceClean
        /\ matchResult  = _TETrace[i].matchResult
        /\ matchResult' = _TETrace[j].matchResult
        /\ driftFetchFailed  = _TETrace[i].driftFetchFailed
        /\ driftFetchFailed' = _TETrace[j].driftFetchFailed
        /\ requestedCommit  = _TETrace[i].requestedCommit
        /\ requestedCommit' = _TETrace[j].requestedCommit
        /\ storedObj  = _TETrace[i].storedObj
        /\ storedObj' = _TETrace[j].storedObj
        /\ indexedDiscovered  = _TETrace[i].indexedDiscovered
        /\ indexedDiscovered' = _TETrace[j].indexedDiscovered

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("InvertedActionCache_TTrace_1797967667.json", _TETrace)

=============================================================================

 Note that you can extract this module `InvertedActionCache_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `InvertedActionCache_TEExpression.tla` file takes precedence 
  over the module `InvertedActionCache_TEExpression` below).

---- MODULE InvertedActionCache_TEExpression ----
EXTENDS Sequences, InvertedActionCache, TLCExt, Toolbox, Naturals, TLC

expression == 
    [
        \* To hide variables of the `InvertedActionCache` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        phase |-> phase
        ,indexEpoch |-> indexEpoch
        ,buildAddedDepOnTpl |-> buildAddedDepOnTpl
        ,selectedConcrete |-> selectedConcrete
        ,requestSuite |-> requestSuite
        ,prFlagsMatch |-> prFlagsMatch
        ,selectedWildcards |-> selectedWildcards
        ,barrierHit |-> barrierHit
        ,availableObjects |-> availableObjects
        ,driftAddedCrossPkg |-> driftAddedCrossPkg
        ,snapshotPartial |-> snapshotPartial
        ,driftFiles |-> driftFiles
        ,overlayMode |-> overlayMode
        ,requestedScope |-> requestedScope
        ,suppressDeletion |-> suppressDeletion
        ,driftKind |-> driftKind
        ,addIncludesH2 |-> addIncludesH2
        ,usedLiveGraph |-> usedLiveGraph
        ,revisionAuth |-> revisionAuth
        ,checkoutCommit |-> checkoutCommit
        ,coverageComplete |-> coverageComplete
        ,storedScope |-> storedScope
        ,baseEpoch |-> baseEpoch
        ,usedZeroBazel |-> usedZeroBazel
        ,storedKind |-> storedKind
        ,prFile |-> prFile
        ,prKind |-> prKind
        ,workspaceClean |-> workspaceClean
        ,matchResult |-> matchResult
        ,driftFetchFailed |-> driftFetchFailed
        ,requestedCommit |-> requestedCommit
        ,storedObj |-> storedObj
        ,indexedDiscovered |-> indexedDiscovered
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_phaseUnchanged |-> phase = phase'
        
        \* Format the `phase` variable as Json value.
        \* ,_phaseJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(phase)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_phaseModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].phase # _TETrace[s-1].phase
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated binary file.

\*
\*---- MODULE InvertedActionCache_TETrace ----
\*EXTENDS IOUtils, InvertedActionCache, TLC
\*
\*trace == IODeserialize("InvertedActionCache_TTrace_1797967667.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE InvertedActionCache_TETrace ----
EXTENDS InvertedActionCache, TLC

trace == 
    <<
    ([selectedConcrete |-> {},matchResult |-> "Exact",revisionAuth |-> TRUE,indexEpoch |-> 0,suppressDeletion |-> FALSE,buildAddedDepOnTpl |-> FALSE,barrierHit |-> FALSE,workspaceClean |-> TRUE,checkoutCommit |-> "C0",prFile |-> "h1",requestedScope |-> "root",driftKind |-> "none",usedLiveGraph |-> FALSE,driftFetchFailed |-> FALSE,indexedDiscovered |-> [A_tpl |-> {}, A_add_c |-> {"h1"}, A_add_l |-> {}, A_tbl_c |-> {"h2"}, A_tbl_l |-> {}, A_gen_c |-> {}, A_gen_l |-> {}, A_nc |-> {}, A_barrier_fg |-> {}, A_wrapper_bt |-> {}],driftAddedCrossPkg |-> FALSE,storedScope |-> "root",phase |-> "init",requestedCommit |-> "C0",coverageComplete |-> TRUE,snapshotPartial |-> FALSE,requestSuite |-> FALSE,availableObjects |-> {"C0", "C1", "Squash", "T0", "T1"},overlayMode |-> "complete",driftFiles |-> {},addIncludesH2 |-> FALSE,storedKind |-> "commit",baseEpoch |-> 0,storedObj |-> "C0",selectedWildcards |-> {},usedZeroBazel |-> FALSE,prKind |-> "M",prFlagsMatch |-> TRUE]),
    ([selectedConcrete |-> {},matchResult |-> "Exact",revisionAuth |-> TRUE,indexEpoch |-> 1,suppressDeletion |-> FALSE,buildAddedDepOnTpl |-> FALSE,barrierHit |-> FALSE,workspaceClean |-> TRUE,checkoutCommit |-> "Squash",prFile |-> "h1",requestedScope |-> "backend",driftKind |-> "none",usedLiveGraph |-> FALSE,driftFetchFailed |-> FALSE,indexedDiscovered |-> [A_tpl |-> {}, A_add_c |-> {"h1", "h2"}, A_add_l |-> {}, A_tbl_c |-> {"h2"}, A_tbl_l |-> {}, A_gen_c |-> {}, A_gen_l |-> {}, A_nc |-> {}, A_barrier_fg |-> {}, A_wrapper_bt |-> {}],driftAddedCrossPkg |-> FALSE,storedScope |-> "mobile",phase |-> "main_moved",requestedCommit |-> "Squash",coverageComplete |-> TRUE,snapshotPartial |-> FALSE,requestSuite |-> FALSE,availableObjects |-> {"C0", "C1", "Squash", "T0", "T1"},overlayMode |-> "complete",driftFiles |-> {},addIncludesH2 |-> TRUE,storedKind |-> "tree",baseEpoch |-> 1,storedObj |-> "T1",selectedWildcards |-> {},usedZeroBazel |-> FALSE,prKind |-> "M",prFlagsMatch |-> TRUE]),
    ([selectedConcrete |-> {},matchResult |-> "Stale",revisionAuth |-> TRUE,indexEpoch |-> 1,suppressDeletion |-> FALSE,buildAddedDepOnTpl |-> FALSE,barrierHit |-> FALSE,workspaceClean |-> TRUE,checkoutCommit |-> "Squash",prFile |-> "readme",requestedScope |-> "backend",driftKind |-> "none",usedLiveGraph |-> FALSE,driftFetchFailed |-> FALSE,indexedDiscovered |-> [A_tpl |-> {}, A_add_c |-> {"h1", "h2"}, A_add_l |-> {}, A_tbl_c |-> {"h2"}, A_tbl_l |-> {}, A_gen_c |-> {}, A_gen_l |-> {}, A_nc |-> {}, A_barrier_fg |-> {}, A_wrapper_bt |-> {}],driftAddedCrossPkg |-> FALSE,storedScope |-> "mobile",phase |-> "pr_evaluated",requestedCommit |-> "Squash",coverageComplete |-> TRUE,snapshotPartial |-> FALSE,requestSuite |-> FALSE,availableObjects |-> {"C0", "C1", "Squash", "T0", "T1"},overlayMode |-> "complete",driftFiles |-> {},addIncludesH2 |-> TRUE,storedKind |-> "tree",baseEpoch |-> 1,storedObj |-> "T1",selectedWildcards |-> {},usedZeroBazel |-> TRUE,prKind |-> "M",prFlagsMatch |-> TRUE])
    >>
----


=============================================================================

---- CONFIG InvertedActionCache_TTrace_1797967667 ----
CONSTANTS
    UseAquerySkeleton = TRUE
    UseStaleDriftWidening = TRUE
    UseSkr1PkgWildcards = TRUE
    GuardFlagMismatch = TRUE
    GuardNoCacheActions = TRUE
    GuardDeclaredOverlay = TRUE
    GuardDriftFetch = TRUE
    GuardNonModifyDrift = TRUE
    GuardUnmatchedExtRepo = TRUE
    GuardSuiteWildcards = TRUE
    GuardManualBarrierBeforeFilter = TRUE
    GuardForwardingBuildTest = TRUE
    GuardRevisionAuth = TRUE
    GuardCumulativeBzlGlob = TRUE
    GuardAncestorPkgSeed = TRUE
    GuardPatchDowngradesOverlay = TRUE
    GuardTypedRevisionMatch = TRUE
    GuardLiveCheckoutAlign = TRUE
    GuardSnapshotSuppression = TRUE

INVARIANT
    _inv

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Tue Dec 22 12:27:48 MST 2026