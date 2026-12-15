From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Indexed Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Resources Typing Sequences Length Examples.

Lemma single_step {W Id Slot F} (m : runtime_model W Id Slot F) p σ q τ :
  transition m p σ q τ ->
  erased_step (Λ := palladium m) ([p],σ) ([q],τ).
Proof.
  intros Hstep. exists []. eapply (step_atomic (Λ := palladium m) p σ q τ [] [] []); done.
Qed.

Definition reaches_result family f (out : outcome nat) after :=
  rtc (erased_step (Λ := palladium example_model))
    ([Running [3] (alias_then_length f)], (initial_state family,None))
    ([Finished out],(after,pending_error out)).

Lemma returned_callback family f after :
  hook_action 5 f 3 (initial_state family) (Returned tt) after ->
  reaches_result family f (length_result (inspect_length 100%Z 5 after 3)) after.
Proof.
  intros Hcall. unfold reaches_result. eapply rtc_l.
  { apply single_step. apply CopyStep with (x := 3). done. }
  eapply rtc_l.
  { apply single_step. eapply CallStep with (x := 3) (r := Returned tt) (after := after);
      [done|exact Hcall]. }
  apply rtc_once, single_step.
  have Heq : pending_error (length_result (inspect_length 100%Z 5 after 3)) =
    Effects.pending (inspect_length 100%Z 5 after 3)
    by destruct (inspect_length 100%Z 5 after 3).
  rewrite Heq. eapply LengthStep with (x := 3); [done|by apply size_exact].
Qed.

Definition after_override :=
  install_slot (initial_state TuplePayload) 3 (Override 7).
Definition after_missing :=
  SequenceState (storage (initial_state TuplePayload)) ∅.
Definition after_append :=
  append_self (initial_state ListPayload) 3 receiver_header receiver_items.

Example reconfigure_outcomes :
  reaches_result TuplePayload Reconfigure (Returned 2%Z) (initial_state TuplePayload) ∧
  reaches_result TuplePayload Reconfigure (Returned 7%Z) after_override ∧
  reaches_result TuplePayload Reconfigure (Raised 5) after_missing.
Proof.
  split; last split.
  - exact (returned_callback TuplePayload Reconfigure (initial_state TuplePayload) (conj eq_refl eq_refl)).
  - exact (returned_callback TuplePayload Reconfigure after_override (conj eq_refl eq_refl)).
  - exact (returned_callback TuplePayload Reconfigure after_missing (conj eq_refl eq_refl)).
Qed.

Example append_outcome :
  reaches_result ListPayload AppendSelf (Returned 3%Z) after_append.
Proof.
  apply (returned_callback ListPayload AppendSelf after_append).
  by exists receiver_header, receiver_items.
Qed.

Example callback_exits_early :
  reaches_result TuplePayload AbortCall (Raised 5) (initial_state TuplePayload).
Proof.
  eapply rtc_l.
  { apply single_step. apply CopyStep with (x := 3). done. }
  apply rtc_once, single_step.
  apply (CallStep example_model [3;3] AbortCall 0 3 (ReturnLength 1)
    (initial_state TuplePayload) (Raised 5) (initial_state TuplePayload)); done.
Qed.

Lemma stale_result_impossible family f out after :
  reaches_result family f out after -> out ≠ Returned 2%Z ->
  ¬ example_safe family f (λ r, r = Returned 2%Z).
Proof.
  intros Hexec Hout Hsafe. apply Hout.
  exact (adequate_result _ _ _ _ Hsafe [] _ out Hexec).
Qed.

(* A stale length proof cannot be supplied to the initialization rule.
   This rules out both incorrect uses of the pre-callback length. *)
Theorem reject_stale_typing family f :
  (family = TuplePayload ∧ f = Reconfigure) ∨ (family = ListPayload ∧ f = AppendSelf) ->
  ¬ (∀ γ η δ, typed (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (initial γ η 3 receiver_header family receiver_items (Some StoredLength))
    (alias_then_length f) (observed (λ r, r = Returned 2%Z))).
Proof.
  intros Hcase Htyped. have Hsafe := derive_safety family f _ Htyped.
  destruct Hcase as [[-> ->]|[-> ->]].
  - exact (stale_result_impossible _ _ _ _ (proj1 (proj2 reconfigure_outcomes))
      (ltac:(discriminate)) Hsafe).
  - exact (stale_result_impossible _ _ _ _ append_outcome (ltac:(discriminate)) Hsafe).
Qed.
