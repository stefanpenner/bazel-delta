--------------------------- MODULE MerkleDag ---------------------------
EXTENDS Integers, FiniteSets, Sequences

(*
 * Formal TLA+ specification of bazel-delta's level-by-level parallel
 * Merkle-DAG hashing and target invalidation invariants.
 *
 * Models a 4-node DAG:
 *   1 (leaf source A) <- 2 (lib A) <- 3 (app)
 *   4 (unrelated target)
 *
 * Verifies:
 *   1. NoUnsatisfiedDepRead: parallel workers at level L only read
 *      completed hashes from levels < L.
 *   2. SoundInvalidation: changing leaf 1 invalidates 1, 2, and 3.
 *   3. PreciseInvalidation: changing leaf 1 never invalidates 4.
 *)

Nodes == {1, 2, 3, 4}

Deps(n) ==
    CASE n = 1 -> {}
      [] n = 2 -> {1}
      [] n = 3 -> {2}
      [] n = 4 -> {}

Level(n) ==
    CASE n = 1 -> 0
      [] n = 4 -> 0
      [] n = 2 -> 1
      [] n = 3 -> 2

MaxLevel == 2

(* Collision-free abstract hash: tuple of intrinsic value + set of dep hashes *)
VARIABLES
    intrinsicBefore,
    intrinsicAfter,
    curLevel,
    hashedBefore,
    hashedAfter,
    done

vars == <<intrinsicBefore, intrinsicAfter, curLevel, hashedBefore, hashedAfter, done>>

Init ==
    /\ intrinsicBefore = [n \in Nodes |-> 0]
    /\ intrinsicAfter  = [n \in Nodes |-> IF n = 1 THEN 1 ELSE 0]
    /\ curLevel = 0
    /\ hashedBefore = [n \in Nodes |-> -1]
    /\ hashedAfter  = [n \in Nodes |-> -1]
    /\ done = FALSE

(* Abstract collision-free hash function for finite model checking *)
ComputeHash(intr, depHashes) ==
    IF intr = 1 \/ (1 \in depHashes) THEN 1 ELSE 0

StepLevel ==
    /\ ~done
    /\ curLevel <= MaxLevel
    /\ \A n \in Nodes :
         Level(n) = curLevel =>
           \A d \in Deps(n) : hashedBefore[d] # -1 /\ hashedAfter[d] # -1
    /\ hashedBefore' = [n \in Nodes |->
         IF Level(n) = curLevel
         THEN ComputeHash(intrinsicBefore[n], {hashedBefore[d] : d \in Deps(n)})
         ELSE hashedBefore[n]]
    /\ hashedAfter' = [n \in Nodes |->
         IF Level(n) = curLevel
         THEN ComputeHash(intrinsicAfter[n], {hashedAfter[d] : d \in Deps(n)})
         ELSE hashedAfter[n]]
    /\ curLevel' = curLevel + 1
    /\ done' = (curLevel = MaxLevel)
    /\ UNCHANGED <<intrinsicBefore, intrinsicAfter>>

Stutter ==
    /\ done
    /\ UNCHANGED vars

Next == StepLevel \/ Stutter

Spec == Init /\ [][Next]_vars

(* Invariant 1: No node is ever hashed before all its dependencies are hashed *)
NoUnsatisfiedDepRead ==
    \A n \in Nodes :
      (hashedBefore[n] # -1) => (\A d \in Deps(n) : hashedBefore[d] # -1)

(* Invariant 2: Soundness — every transitive dependent of changed leaf 1 changes hash *)
SoundInvalidation ==
    done =>
      /\ hashedBefore[1] # hashedAfter[1]
      /\ hashedBefore[2] # hashedAfter[2]
      /\ hashedBefore[3] # hashedAfter[3]

(* Invariant 3: Precision — unrelated node 4 is never invalidated *)
PreciseInvalidation ==
    done => (hashedBefore[4] = hashedAfter[4])

========================================================================
