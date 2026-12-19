From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph ReplyRoots
  EvalScene ExtendedScene ExtendedTrace CheckedTrace.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedGraph CountedTransition
  RegisteredResult RegisteredSweep CaptureSweep ExtendedInputs CheckedExample.

(* The selected graph has no traceback or interpreter reserve edges.
   A future call requiring a retired label needs a new reserve proof. *)
Definition held k := sweep pool (reply_roots (roots k) (outcome k)).
Definition after k := sweep (held k) (roots k).
Definition retired_at_close k := candidates (held k) (roots k).
Definition plain : object_record nat := ObjectRecord 0 Ordinary ∅ [].

Lemma protects_result k : live (held k) (reply_id (outcome k)).
Proof. apply check_live_exact. destruct k; by vm_compute. Qed.

Lemma last_occurrences :
  retired_at_close Duplicate !! arity_error = Some plain ∧
  retired_at_close NoStorage !! memory_error = Some plain ∧
  retired_at_close ReturnDefaults !! defaults_tuple = Some plain ∧
  live (after Aliases) value.
Proof. repeat split; try apply check_live_exact; by vm_compute. Qed.

(* The same diagnostic is retained by a separate interpreter root. *)
Lemma reserved :
  let rs := roots NoStorage ⊎ {[+ memory_error +]} in
  let first := sweep pool (reply_roots rs (outcome NoStorage)) in
  live (sweep first rs) memory_error.
Proof. intros rs first. apply check_live_exact. by vm_compute. Qed.

Section Graph.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation caller γ k := (resources (root γ) (input k)).
  Local Notation capture γ η k :=
    (CaptureSweep.retained γ η pool (final k) (roots k) (outcome k)).
  Local Notation closed γ η k :=
    (CaptureSweep.closed γ η pool (final k) (roots k) (outcome k) drop).

  Definition kept k := (∃ γ η,caller γ k ∗ capture γ η k)%I.
  Definition discharged k := (∃ γ η,caller γ k ∗ closed γ η k)%I.

  Theorem run k : ⊢ |==> kept k.
  Proof.
    iMod (CheckedExample.run k) as (γ η) "(Hfacts & Ha & Hr)".
    iMod (capture_first γ η pool (final k) (roots k) (outcome k)
      with "Hfacts Hr") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem sweep_pending k : CheckedExample.retained k ==∗ kept k.
  Proof.
    iIntros "H". iDestruct "H" as (γ η) "(Hfacts & Ha & Hr)".
    iMod (sweep_first γ η pool (final k) (roots k) (outcome k)
      with "Hfacts Hr") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem finish k : kept k ==∗ discharged k.
  Proof.
    iIntros "H". iDestruct "H" as (γ η) "[Ha H]".
    iMod (CaptureSweep.close γ η pool (final k) (roots k) (outcome k) drop
      with "H") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem retire k x :
    retired_at_close k !! x = Some plain ->
    kept k ==∗ ∃ γ η,caller γ k ∗ group_facts γ (records (after k)) ∗
      counted γ (after k) η (drop (reply_id (outcome k)) None (final k)) (roots k) None ∗
      retired γ x.
  Proof.
    iIntros (Hx) "H".
    iMod (finish k with "H") as (γ η) "(Ha & Hfacts & Hw & _ & Hlast)".
    iModIntro. iExists γ,η. iFrame "Ha Hfacts Hw".
    by iApply (retired_member _ _ _ _ Hx with "Hlast").
  Qed.

  (* Rejection drops the temporary tuples and function first. The
     captured error is closed later with a clear indicator. *)
  Corollary duplicate :
    ⊢ |==> ∃ γ η,caller γ Duplicate ∗ group_facts γ (records (after Duplicate)) ∗
      counted γ (after Duplicate) η (drop arity_error None (final Duplicate))
        (roots Duplicate) None ∗ retired γ arity_error.
  Proof.
    iMod (run Duplicate) as "H".
    by iApply (retire Duplicate arity_error (proj1 last_occurrences) with "H").
  Qed.
End Graph.
