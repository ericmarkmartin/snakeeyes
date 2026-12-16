From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  Block GetterHeap GetterProgram OperandProgram OperandOutcome OperandLayout
  OperandPair OperandReentry.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds
  SequenceBounds OperandHistory OperandProjection.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.

(* The log stores the newest retain first. On normal return the
   second invocation sees the replaced descriptor and retains 13
   just once. A failed first call has no following invocation. *)
Definition twice_log abort w log :=
  match sample_result abort w with
  | Returned _ => 13 :: operand_log abort w log
  | Raised _ => operand_log abort w log
  end.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation m := (stack_semantics (compiled_operands ptr syms)).
  Local Notation sample := (mixed_sample ptr syms).
  Local Notation mark := (tagged_exit (Id:=nat) ObjectValue).
  Definition paired abort := twice_effect (call m 10 (sample_args abort)).

  Theorem paired_history abort w log :
    call_bound syms (paired abort) (w,log) (operand_capacity abort w)
      (twice_result abort w) (Replaced,twice_log abort w log).
  Proof.
    unfold paired,twice_effect.
    have Hlast (history : list nat) :
      call_bound syms (chain (call m 10 (sample_args false)) (λ _,succeed 2))
        (Replaced,history) 1 (Returned 2) (Replaced,13::history).
    { eapply bound_continue with (n:=1) (k:=0) (x:=13) (mid:=(Replaced,13::history)).
      - exact (operand_history ptr syms false Replaced history).
      - apply bound_local. done. }
    destruct w as [[|]|],abort;
      try by apply bound_stop; apply operand_history.
    - eapply bound_continue with (n:=1) (k:=1) (x:=14)
        (mid:=(Replaced,operand_log false (Installed false) log)).
      + exact (operand_history ptr syms false (Installed false) log).
      + apply Hlast.
    - eapply bound_continue with (n:=1) (k:=1) (x:=13)
        (mid:=(Replaced,operand_log false Replaced log)).
      + exact (operand_history ptr syms false Replaced log).
      + apply Hlast.
  Qed.

  (* Every possible lexical observation uses two actual completed
     calls, or stops after the first failed one. Keep the private
     machine state existential since stack locations can differ. *)
  Theorem paired_runs abort w log σ post :
    linked syms σ ->
    (evaluate_block sample Possible twice (sample_args abort) ((w,log),σ) post <->
      ∃ τ, paired abort ((w,log),σ) (twice_result abort w) ((Replaced,twice_log abort w log),τ) ∧
        preserved σ τ ∧ post (mark (twice_result abort w)) ((Replaced,twice_log abort w log),τ)).
  Proof.
    intros Hlink. rewrite (twice_execution _ _ _ (sample_execution ptr syms abort)). split.
    - intros (r & [t τ] & Hrun & Hpost).
      destruct (proj1 (paired_history abort w log σ Hlink) _ _ _ Hrun) as [-> [-> Hp]].
      by exists τ.
    - intros (τ & Hrun & _ & Hpost). by exists (twice_result abort w),((Replaced,twice_log abort w log),τ).
  Qed.

  Definition report_pair abort w log σ : expression_result nat -> world -> Prop :=
    λ r t, r = mark (twice_result abort w) ∧ t.1 = (Replaced,twice_log abort w log) ∧ preserved σ t.2.

  Theorem paired_returns abort w log σ :
    linked syms σ -> capacity σ (operand_capacity abort w) ->
    evaluate_block sample Possible twice (sample_args abort) ((w,log),σ)
      (report_pair abort w log σ).
  Proof.
    intros Hlink Hspace. apply (paired_runs _ _ _ _ _ Hlink).
    destruct (proj2 (paired_history abort w log σ Hlink) Hspace) as (τ & Hrun & Hp).
    by exists τ.
  Qed.
End History.
