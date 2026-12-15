From Stdlib Require Import String ZArith Lia.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import language adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing Sequences Length
  Initialization Safety Examples Counterexamples Named NamedRuns NamedEvaluation
  Correspondence SharedLength ObservedLength SlotProgram SlotBinding Analysis Identity
  PairAnalysis ResolvedPair PairBootstrap PairExamples CaughtExamples TimingExamples
  CallbackRefinement ImplementedCalls HookLabels.

Local Open Scope string_scope.

Section Client.
  Variable limit : Z.
  Local Notation model := (named_slots limit 5).
  Local Notation machine := (named_machine (Name := string) model).

  (* Repeat the original client proof with installed method bodies. *)
  Theorem slot_client_safe family f items known :
    size_case family f items known ->
    adequate (Λ := machine) NotStuck (size_program f) (initial_state family,None)
      (size_exit limit 5 3 receiver_header family items known).
  Proof.
    intros Hcase. eapply lift_lowered; first reflexivity.
    apply (typed_state_adequacy model objects exampleΣ).
    iIntros (δ). iMod (bootstrap_sequence 5 (starting_heap family) 3 receiver_header family
      receiver_items exampleΣ) as (γ η) "(Hroots & Hw & Henv)".
    - apply check_closed_exact. destruct family; vm_compute; reflexivity.
    - by destruct family.
    - apply check_live_exact. by destruct family.
    - iModIntro. iExists γ, (sequence_extra 5 γ η),
        (initial γ η 3 receiver_header family receiver_items (Some StoredLength)),
        (observed_sequence limit 5 γ η 3 receiver_header family items known).
      iFrame "Hroots Hw Henv". iSplit; first done. iSplit.
      + iPureIntro. apply typed_named_slots. by apply observe_callback.
      + iIntros (after out) "Hr HQ". by iApply (observe_exit with "Hr HQ").
  Qed.

  Definition slot_client_trace family f out σ :=
    language.nsteps (Λ := machine) 3 ([size_program f],(initial_state family,None)) []
      ([NamedFinished out],σ).

  Lemma run_slot_client family f after :
    hook_action 5 f 3 (initial_state family) (Returned tt) after ->
    let out := length_result (inspect_length limit 5 after 3) in
    slot_client_trace family f out (after,pending_error out).
  Proof.
    intros Hcall out. eapply named_prepend; first by eapply NCopyStep with (v := 3).
    eapply named_prepend.
    { eapply NCallStep with (v := 3) (r := Returned tt) (after := after); [done|exact Hcall]. }
    eapply named_prepend; last exact (language.nsteps_refl _).
    have Heq : pending_error out = Effects.pending (inspect_length limit 5 after 3).
    { unfold out. by destruct (inspect_length limit 5 after 3). }
    rewrite Heq. unfold out. eapply NLengthStep with (v := 3); first done.
    by apply body_dispatch, size_exact.
  Qed.

  Definition box_execution :=
    slot_client_trace TuplePayload (Install (Override 7)) (Returned 7%Z) (after_override,None) ∧
    slot_trace limit 5 (Override 7) 3 after_override (Returned 7%Z) after_override 3.

  Lemma box_programs : (7 <= limit)%Z -> box_execution.
  Proof.
    intros Hbound. split.
    - have Hrun := run_slot_client TuplePayload (Install (Override 7)) after_override
        (conj eq_refl eq_refl).
      have Hout : length_result (inspect_length limit 5 after_override 3) = Returned 7%Z.
      { change (length_result (checked_length limit 5 7) = Returned 7%Z).
        by apply (checked_value _ _ 7). }
      by rewrite Hout in Hrun.
    - exact (proj1 (slot_computes limit 5 after_override 3 (Override 7) eq_refl)).
  Qed.
End Client.

Example checked_after_return :
  slot_trace 6%Z 5 (Override 7) 3 after_override (Returned 7%Z) after_override 3 ∧
  size_action (named_slots 6%Z 5) 3 after_override (Raised 5) after_override ∧
  convert_scalar 6%Z 5 (Returned (-1)%Z) = Raised 5.
Proof.
  split; first exact (proj1 (slot_computes 6%Z 5 after_override 3 (Override 7) eq_refl)).
  split; [by apply body_dispatch, size_exact|by apply pack_invalid; lia].
Qed.

Example primitive_delegation :
  slot_trace 100%Z 5 StoredLength 3 after_append (Returned 3%Z) after_append 3.
Proof. exact (proj1 (slot_computes 100%Z 5 after_append 3 StoredLength eq_refl)). Qed.

Example absent_slot_skips_the_body :
  size_action (named_slots 100%Z 5) 3 after_missing (Raised 5) after_missing.
Proof. by apply body_dispatch, size_exact. Qed.

(* Both the possible append callback and the length slot are supplied
   by separately executed named programs. *)
Theorem retry_and_length_bodies :
  let model := runtime_layer (paired_model 100%Z 5 receivers)
    (dispatch_callbacks 100%Z 5 "x" receivers DirectReturn) (invoke_body 100%Z 5) in
  let start := pair_start (two_lists true 7) receivers (pair_headers true) pair_kinds (pair_rows 7) in
  adequate (Λ := named_machine model) NotStuck
    (NamedFrame [("a",3);("b",7)] [] retry_callback) (start,None)
    (λ out σ, out = Returned 3%Z ∧ exit_valid objects out σ).
Proof.
  intros model start. eapply (pair_report_entries TrackUpdates 100%Z 5 (two_lists true 7)
    receivers (pair_headers true) pair_kinds (pair_rows 7) "a" "b");
    [done| |done|done| | | | |].
  - by apply check_closed_exact.
  - by apply check_live_exact.
  - apply resolve_dispatch.
  - apply slot_refinement.
  - exact (eq_refl (Some (single_value 3%Z))).
  - intros out Hout. by eapply proves_value_sound; last exact Hout.
Qed.
