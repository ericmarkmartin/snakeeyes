From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Indexed Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Measurements Examples Counterexamples.

Definition test_zero : code hook := IfZero 0 (ReturnConstant (-1)%Z) (ReturnScalar 0).
Definition after_zero :=
  install_slot (initial_state TuplePayload) 3 (Override 0).

Definition classify_trace out after :=
  rtc (erased_step (Λ := palladium example_model))
    ([Running [3] classify_length], (initial_state TuplePayload,None))
    ([Finished out], (after,pending_error out)).

Lemma reach_test after :
  storage after = storage (initial_state TuplePayload) ->
  let r := inspect_length 100%Z 5 after 3 in
  rtc (erased_step (Λ := palladium example_model))
    ([Running [3] classify_length], (initial_state TuplePayload,None))
    ([bind_result [3;3] [] test_zero r], (after,Effects.pending r)).
Proof.
  intros Hstore r. eapply rtc_l.
  { apply single_step. apply CopyStep with (x := 3). done. }
  eapply rtc_l.
  { apply single_step.
    eapply CallStep with (x := 3) (r := Returned tt) (after := after); done. }
  apply rtc_once, single_step. eapply BindLengthStep with (x := 3); [done|by apply size_exact].
Qed.

Example zero_takes_constant_branch :
  classify_trace (Returned (-1)%Z) after_zero.
Proof.
  eapply rtc_trans; first exact (reach_test after_zero eq_refl).
  eapply rtc_l.
  { apply single_step. eapply IfZeroStep with (z := 0%Z). done. }
  apply rtc_once, single_step, ConstantStep.
Qed.

Example nonzero_reads_register :
  classify_trace (Returned 7%Z) after_override.
Proof.
  eapply rtc_trans; first exact (reach_test after_override eq_refl).
  eapply rtc_l.
  { apply single_step. eapply IfZeroStep with (z := 7%Z). done. }
  apply rtc_once, single_step, ScalarStep. done.
Qed.

Example missing_slot_skips_test :
  classify_trace (Raised 5) after_missing.
Proof. exact (reach_test after_missing eq_refl). Qed.
