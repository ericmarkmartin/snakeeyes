From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language Budget Bounds ReturnObject FrameLink.

(* Delivery costs one machine step. Every step in either frame is
   counted using the original instruction budget. *)
Definition linked_remaining {Id F} (p : linked_process Id F) :=
  match p with
  | Callee q next => S (remaining q + depth next)
  | Caller q => remaining q
  end.

Section Bounds.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation L := (linked_machine m).
  Local Notation steps := (nsteps (Λ := L)).

  Lemma linked_counted : counted L linked_remaining.
  Proof.
    intros p σ κ q τ forks [-> [-> Hstep]]. split; first done. split; first done.
    destruct Hstep as [p σ q τ next H|w r next|p σ q τ H]; simpl.
    - have Hlt := transition_decreases _ _ _ _ _ H. lia.
    - destruct r; simpl; lia.
    - by eapply transition_decreases.
  Qed.

  Theorem linked_prefix_bound n p σ κ ρ :
    steps n ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ n + linked_remaining q <= linked_remaining p.
  Proof. apply (counted_prefix L linked_remaining linked_counted). Qed.

  Theorem linked_complete_prefix p σ φ n κ ρ :
    adequate (Λ := L) NotStuck p σ φ ->
    steps n ([p],σ) κ ρ ->
    ∃ k v υ, n + k <= linked_remaining p ∧ steps k ρ [] ([linked_value v],υ) ∧ φ v υ.
  Proof. apply (counted_completion L linked_remaining linked_counted). Qed.

  Corollary linked_completion p σ φ :
    adequate (Λ := L) NotStuck p σ φ ->
    ∃ k v υ, k <= linked_remaining p ∧ steps k ([p],σ) [] ([linked_value v],υ) ∧ φ v υ.
  Proof.
    intros Hsafe. apply (counted_suffix L linked_remaining linked_counted p σ φ Hsafe
      (linked_remaining p)); done.
  Qed.
End Bounds.
