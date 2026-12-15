From Stdlib Require Import String ZArith.
From iris.program_logic Require Import language.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named NamedRuns ReturnObject
  MethodEffect DynamicMethods ObjectCatchChecks.

Local Open Scope string_scope.
Local Notation active := (effectful_methods example_model 5 (table_lookup [])).
Local Notation machine := (named_machine (Name := string) (return_model active)).
Local Notation start := (initial_state ListPayload).
Local Notation appended := (append_self start 3 receiver_header receiver_items).
Local Notation steps := (language.nsteps (Λ := machine)).

Definition handled_trace body n out after :=
  steps n ([NamedFrame [("x",3)] [] body], ((start,None),None)) []
    ([NamedFinished (result_status out)], ((after,result_channel out),pending_error out)).

Lemma finish_pick xs :
  fetch "x" xs = Some 3 ->
  steps 3 ([NamedFrame xs [] select_new], ((appended,None),None)) []
    ([NamedFinished (Returned 0%Z)], ((appended,Some 3),None)).
Proof.
  intros Hx. eapply named_prepend.
  { eapply NBindItemStep with (v := 3) (r := Returned 3) (after := (appended,None)); first done.
    split; first done. split; last done. by exists receiver_header,ListPayload,[4;4;3]. }
  eapply named_prepend.
  { by eapply NCallStep with (v := 3) (r := Returned tt) (after := (appended,Some 3)). }
  eapply named_prepend; first apply NConstantStep. constructor.
Qed.

Example immediate_self : handled_trace retry_item 5 (Returned 3) appended.
Proof.
  eapply named_prepend; first by eapply NCopyStep with (v := 3).
  eapply named_prepend.
  { eapply NTryCallStep with (v := 3) (r := Returned tt) (after := (appended,None)); first done.
    split; first done. split; last done. exists receiver_header,receiver_items.
    split; first done. by left. }
  by apply finish_pick.
Qed.

(* On the error path, the pending indicator is set for one step.
   Recovery starts with that root in a new local and an empty indicator. *)
Lemma run_handler handler n out after :
  steps n ([NamedFrame [("error",5);("y",3);("x",3)] [] handler], ((start,None),None)) []
    ([NamedFinished (result_status out)], ((after,result_channel out),pending_error out)) ->
  handled_trace (guarded_append handler) (3+n) out after.
Proof.
  intros Hnext. eapply named_prepend; first by eapply NCopyStep with (v := 3).
  eapply named_prepend.
  { eapply NTryCallStep with (v := 3) (r := Raised 5) (after := (start,None)); first done.
    split; first done. split; last done. exists receiver_header,receiver_items.
    split; first done. by right. }
  eapply named_prepend; first apply NCaptureStep. exact Hnext.
Qed.

Example retried_self : handled_trace retry_item 8 (Returned 3) appended.
Proof.
  apply (run_handler retry_body 5). eapply named_prepend.
  { eapply NCallStep with (v := 5) (r := Returned tt) (after := (start,None)); first done.
    split; first done. split; last done. split; last done. by eexists. }
  eapply named_prepend.
  { eapply NCallStep with (v := 3) (r := Returned tt) (after := (appended,None)); first done.
    split; first done. split; last done. by exists receiver_header,receiver_items. }
  by apply finish_pick.
Qed.

Example reraised_copy : handled_trace (guarded_append copied_rethrow) 6 (Raised 5) start.
Proof.
  apply (run_handler copied_rethrow 3). eapply named_prepend; first by eapply NCopyStep with (v := 5).
  eapply named_prepend.
  { eapply NCallStep with (v := 5) (r := Returned tt) (after := (start,None)); first done.
    split; first done. split; last done. split; last done. by eexists. }
  eapply named_prepend; first by eapply NRaiseStep with (e := 5). constructor.
Qed.
