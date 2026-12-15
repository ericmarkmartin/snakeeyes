From Stdlib Require Import String ZArith.
From iris.program_logic Require Import language.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Size.
From SnakeEyes.Palladium Require Import Language Sequences Examples Named NamedRuns SlotProgram
  MethodEffect MethodAppend MethodExamples ReturnObject ReturnScalarCall MethodItem.

Local Open Scope string_scope.

Section Traces.
  Variable limit : Z.
  Local Notation primitive := (sequence_model limit 5).
  Local Notation table := (replace_override 7 TryAppendSelf 7%Z).
  Local Notation model := (return_model (item_model limit)).
  Local Notation machine := (named_machine (Name := string) model).
  Local Notation start := ((initial_state ListPayload,None),None).

  Definition method_item_run (out : api_result nat nat) after :=
    language.nsteps (Λ := machine) (match out with Returned _ => 6 | Raised _ => 3 end)
      ([NamedFrame [("x",3)] [] method_item],start) []
      ([NamedFinished (result_status out)],((after,result_channel out),pending_error out)).

  Lemma item_append_failure : method_item_run (Raised 5) before_method.
  Proof.
    eapply named_prepend; first by eapply NCopyStep with (v := 3).
    eapply named_prepend.
    { by eapply NCallStep with (v := 3) (r := Returned tt) (after := (before_method,None)). }
    eapply named_prepend; last exact (language.nsteps_refl _).
    eapply NBindLengthStep with (v := 3) (r := Raised 5); first done.
    apply before_length. split; first done. split; last done.
    apply (method_dispatch primitive 5 table (Override 7) TryAppendSelf 7%Z
      3 before_method _ _ eq_refl eq_refl).
    exists (Raised 5). split; last done.
    exists receiver_header, receiver_items. split; first done. by right.
  Qed.

  Lemma item_append_success : (7 <= limit)%Z -> method_item_run (Returned 3) after_method.
  Proof.
    intros Hlimit.
    have Hchecked := Sequences.checked_value limit 5 7 Hlimit.
    destruct (checked_length limit 5 7) as [n|e] eqn:Hn; last discriminate.
    eapply named_prepend; first by eapply NCopyStep with (v := 3).
    eapply named_prepend.
    { by eapply NCallStep with (v := 3) (r := Returned tt) (after := (before_method,None)). }
    eapply named_prepend.
    { eapply NBindLengthStep with (v := 3) (r := Returned n) (after := (after_method,None)); first done.
      apply before_length. split; first done. split; last done.
      apply (method_dispatch primitive 5 table (Override 7) TryAppendSelf 7%Z
        3 before_method _ _ eq_refl eq_refl).
      exists (Returned tt). split; last by symmetry.
      exists receiver_header, receiver_items. split; first done. by left. }
    eapply named_prepend.
    { eapply NBindItemStep with (v := 3) (r := Returned 3) (after := (after_method,None)); first done.
      split; first done. split; last done. by exists receiver_header,ListPayload,[4;4;3]. }
    eapply named_prepend.
    { by eapply NCallStep with (v := 3) (r := Returned tt) (after := (after_method,Some 3)). }
    eapply named_prepend; first apply NConstantStep. constructor.
  Qed.
End Traces.
