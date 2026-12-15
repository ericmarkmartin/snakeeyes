From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Resources Typing Safety Sequences Length
  Tactics Handling Examples Counterexamples.

Definition recovery := Call InspectRecord 0 (ReturnConstant 0).
Definition fallible_call := TryCall MayFail 0 (ReturnConstant 1) recovery.
Definition restore_older :=
  TryCall AbortCall 0 (ReturnScalar 0)
    (TryCall AbortCall 1 (ReturnScalar 0) (RaiseLocal 1)).

Definition checked_exit (φ : outcome nat -> Prop) out σ :=
  φ out ∧ exit_valid objects out σ.

Lemma check_exits body φ :
  (∀ γ η δ, typed (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (initial γ η 3 receiver_header TuplePayload receiver_items (Some StoredLength))
    body (observed φ)) ->
  state_safe TuplePayload body (checked_exit φ).
Proof.
  intros Htyped. eapply derive_state_safety with (Q := λ _ _, observed φ); first exact Htyped.
  iIntros (γ η after out) "Hr %Hφ".
  iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) after out with "Hr") as %H.
  done.
Qed.

(* On failure, the pending indicator must be clear before the next
   callback, which dereferences the newly captured local. *)
Example recovered_callback :
  state_safe TuplePayload fallible_call
    (checked_exit (λ out, out = Returned 1%Z ∨ out = Returned 0%Z)).
Proof.
  apply check_exits. intros γ η δ. eapply try_unchanged; [apply optional_failure|reflexivity| |].
  - intros _. palladium_step. iIntros (w) "_". by iLeft.
  - intros _. eapply continue_inspection; first reflexivity.
    palladium_step. iIntros (w) "_". by iRight.
Qed.

(* Both captures return the reserved instance. RaiseLocal 1 moves
   the older reference into the pending slot, releasing the newer
   occurrence and the original argument. The success arms are dead. *)
Example nested_capture_and_raise :
  state_safe TuplePayload restore_older (checked_exit (λ out, out = Raised 5)).
Proof.
  apply check_exits. intros γ η δ.
  eapply try_unchanged; [apply always_fails|reflexivity|done|]. intros _.
  eapply try_unchanged; [apply always_fails|reflexivity|done|]. intros _.
  apply restore_fault; first done. by iIntros (w) "_".
Qed.

Example guaranteed_success :
  state_safe TuplePayload (TryCall Keep 0 (ReturnConstant 7) (RaiseLocal 1))
    (checked_exit (λ out, out = Returned 7%Z)).
Proof.
  apply check_exits. intros γ η δ.
  eapply try_unchanged; [apply always_succeeds|reflexivity| |done].
  intros _. palladium_step. by iIntros (w) "_".
Qed.

Example ordinary_object_cannot_be_raised :
  stuck (Λ := palladium example_model) (Running [3] (RaiseLocal 0)) (initial_state TuplePayload,None).
Proof. apply invalid_raise_stuck with (x := 3); [done|discriminate]. Qed.

Local Notation start := (initial_state TuplePayload).
Local Notation run := (rtc (erased_step (Λ := palladium example_model))).

Example normal_path :
  run ([Running [3] fallible_call],(start,None)) ([Finished (Returned 1%Z)],(start,None)).
Proof.
  eapply rtc_l.
  { apply single_step. eapply TryCallStep with (x := 3) (r := Returned tt) (after := start).
    - done.
    - split; last done. by left. }
  apply rtc_once, single_step, ConstantStep.
Qed.

Lemma pending_before_capture :
  run ([Running [3] fallible_call],(start,None)) ([Catching [3] [] 5 recovery],(start,Some 5)).
Proof.
  apply rtc_once, single_step.
  apply (TryCallStep example_model [3] MayFail 0 3 (ReturnConstant 1) recovery start (Raised 5) start).
  - done.
  - split; last done. by right.
Qed.

Example recovered_path :
  run ([Running [3] fallible_call],(start,None)) ([Finished (Returned 0%Z)],(start,None)).
Proof.
  eapply rtc_trans; first exact pending_before_capture.
  eapply rtc_l; first by apply single_step, CaptureStep.
  eapply rtc_l.
  { apply single_step. eapply CallStep with (x := 5) (r := Returned tt) (after := start).
    - done.
    - split; last done. exists (ObjectRecord 0 Ordinary ∅ []). done. }
  apply rtc_once, single_step, ConstantStep.
Qed.
