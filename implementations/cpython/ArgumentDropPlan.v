From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram LastRoot QuietPrefix ContextEdge ContextCases
  ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.CPython Require Import ReferenceCounts ExactCounts ExactCountUpdate ExactLast
  TupleDropBound.

Local Open Scope nat_scope.

(* This finite example tracks every dynamic reference. The shared
   static type and singleton each have a saturated low word. *)
Definition argument_outside (_ : nat) := 0.
Definition argument_fixed (x : nat) := bool_decide (x = 0 ∨ x = singleton).

Local Notation value := (exact_value argument_outside argument_fixed).
Local Notation room := (retainable argument_outside argument_fixed).
Local Notation shared := (shared_after argument_outside argument_fixed).
Local Notation last := (exact_last argument_outside argument_fixed).

Definition accessible b :=
  live (image b) (item b) ∧ room (image b) (handles b) (item b).

Lemma old_accessible twice : accessible (initial twice).
Proof.
  split; first by exists (tuple (items twice)); destruct twice.
  have Hn : value (before twice) rs old = 1%Z by destruct twice; vm_compute.
  right. change (0 < value (before twice) rs old < max_int u32)%Z. by rewrite Hn.
Qed.

Lemma answer_accessible twice order : accessible (second twice order).
Proof.
  split.
  - destruct order; [exists (tuple [7])|exists (tuple [8])]; by destruct twice.
  - have Hn : value (image (second twice order)) (handles (second twice order))
      (item (second twice order)) = 3%Z by destruct order, twice; vm_compute.
    right. by rewrite Hn.
Qed.

Lemma setting_room twice :
  room (before twice) (handles (held twice)) target.
Proof.
  have Hn : value (before twice) (handles (held twice)) target = 2%Z by destruct twice; vm_compute.
  right. by rewrite Hn.
Qed.

Lemma held_after_commit twice :
  shared (installed twice) (handles (held twice)) old.
Proof.
  have Hn : value (installed twice) (handles (held twice)) old = 1%Z by destruct twice; vm_compute.
  right. by rewrite Hn.
Qed.

Lemma last_argument twice order :
  last (installed twice) (ledger order) old.
Proof. repeat split. by apply last_tuple. Qed.

Definition first_drops (twice : bool) := if twice then [payload] else [].

Lemma argument_queue twice order :
  first active (ledger order) (rev (items twice)) = Some (first_drops twice, payload, []).
Proof. by destruct order, twice; vm_compute. Qed.

Lemma argument_bound twice order :
  below_immortal argument_outside argument_fixed active (ledger order) (rev (items twice)).
Proof.
  intros x Hx _. have -> : x = payload.
  { destruct twice; cbn in Hx; set_solver. }
  by destruct order, twice; vm_compute.
Qed.
