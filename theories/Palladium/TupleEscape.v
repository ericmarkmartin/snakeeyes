From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Tracing CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples TupleExamples ProjectionRoots
  SequenceSweep ProjectionSweep ProjectionCaller ProjectionRuns.

(* The exact ledger replaces one input occurrence by one output. In
   these examples the exception at 5 is both a reserved root and a
   valid tuple element. All unmarked tuple owners lose their rows. *)
Local Notation escaped outside i :=
  (projection_behavior 100%Z 5 3 tuple_items i tuple_state outside).
Local Notation collected outside r := (projection_boundary outside 5 tuple_state r).

Lemma escape_run outside i :
  rooted tuple_heap outside ->
  escaped outside i (item_result 5 tuple_items i).
Proof.
  intros Houtside. destruct tuple_valid as (Hclosed & Hvalid & Hlive).
  by apply (projected_runs _ _ _ receiver_header TuplePayload).
Qed.

Lemma escape_empty : rooted tuple_heap ∅.
Proof. intros z Hz. multiset_solver. Qed.

Example projected_outlives_tuple :
  let after := collected ∅ (Returned 4) in
  escaped ∅ 1%Z (Returned 4) ∧
  objects after !! 3 = Some None ∧ payloads (storage after) !! 3 = None ∧
  object_at (objects after) 4 (ObjectRecord 0 Ordinary ∅ []) ∧
  objects after !! 6 = Some None.
Proof.
  intros after. split; first by apply escape_run, escape_empty.
  vm_compute. by repeat split.
Qed.

Example pending_outlives_tuple :
  let after := collected ∅ (Raised 5) in
  escaped ∅ 4%Z (Raised 5) ∧
  objects after !! 3 = Some None ∧ payloads (storage after) !! 3 = None ∧
  objects after !! 4 = Some None ∧
  object_at (objects after) 5 (ObjectRecord 0 Ordinary ∅ []).
Proof.
  intros after. split; first by apply escape_run, escape_empty.
  vm_compute. by repeat split.
Qed.

(* A normal return of identity 5 must be distinguishable from
   raising that same object. Their swept graphs happen to coincide. *)
Example same_identity_different_channel :
  escaped ∅ 3%Z (Returned 5) ∧ escaped ∅ 4%Z (Raised 5) ∧
  collected ∅ (Returned 5) = collected ∅ (Raised 5) ∧
  caller_roots (∅ : gmultiset nat) 5 (Returned 5) ≠ caller_roots ∅ 5 (Raised 5).
Proof.
  split; first by apply escape_run, escape_empty.
  split; first by apply escape_run, escape_empty. split; first done.
  rewrite /caller_roots /projection_roots. multiset_solver.
Qed.

Example outside_reader_preserves_tuple :
  let outside := {[+ 3 +]} in
  let after := collected outside (Returned 4) in
  escaped outside 0%Z (Returned 4) ∧
  payloads (storage after) !! 3 = Some (receiver_header,Published TuplePayload tuple_items) ∧
  object_at (objects after) 6 (ObjectRecord 0 Ordinary ∅ []).
Proof.
  intros outside after. split.
  - apply escape_run. intros z Hz.
    have -> : z = 3 by unfold outside in *; multiset_solver.
    by apply check_live_exact.
  - vm_compute. by split.
Qed.
