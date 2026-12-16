From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame FrameSteps
  StatementSlots WithTail StatementRaise StatementFinally Statements StatementCalls StatementTrace
  CatchSlot CatchTrace CatchDecision CatchJobs CatchSource CatchHeap CatchProgram CatchLocalTrace
  ReboundProgram ReboundEffects.

Local Open Scope string_scope.
Local Open Scope nat_scope.
Definition assigned_names := "err"::rebound_names.
Definition assigned_slots := 6::rebound_args.

Section Trace.
  Variable suppress : bool.
  Local Notation ctx := (rebound_model suppress).
  Local Notation sem t names := (evaluate_statement rebound_api ctx catch_table t names).
  Local Notation initial := (sem catch_scope rebound_names).
  Local Notation matched := (sem caught assigned_names).
  Local Notation inside := (sem caught ("err"::assigned_names)).
  Local Notation target :=
    (statement_expression (rebound_api caught) catch_table rebound_names (Expr.Return rebound_guard)).

  Lemma rebound_protected w :
    transition_at (initial (return_argument "fail" "manager") rebound_args)
      w (rebound_args,Raised 13) w.
  Proof.
    intros [ys r] u.
    rewrite (@returning_local_call string String.string_dec link_world unit nat _ _ rebound_api ctx catch_table catch_scope rebound_names
      rebound_args "fail" "manager" 14 42 w _ u eq_refl eq_refl).
    cbn [fst snd rebound_api replace_calls call_object]. rewrite (rebound_fail w). naive_solver.
  Qed.

  Lemma rebound_test w :
    effect_at (test_catch (rebound_policy caught) 13 target rebound_args) w (Returned true) w.
  Proof.
    eapply chain_success_at with (value:=31) (mid:=w).
    - exact (@loaded_local string String.string_dec link_world nat rebound_api catch_table caught rebound_names rebound_args
        "kind" 31 w eq_refl).
    - apply (match_valid (rebound_policy caught) 13 31 w [31]); first done. constructor. done.
  Qed.

  Lemma use_assignment t names xs w :
    fetch "err" (zip names (body_inputs xs)) = Some (ObjectValue 6) ->
    fetch "echo" (zip names (body_inputs xs)) = Some (ObjectValue 8) ->
    transition_at (sem t names (return_argument "echo" "err") xs)
      w (xs,Returned 6) w.
  Proof.
    intros Hx Hf [ys r] u.
    rewrite (@returning_local_call string String.string_dec link_world unit nat _ _ rebound_api ctx catch_table t names xs
      "echo" "err" 8 6 w _ u Hf Hx).
    cbn [fst snd rebound_api replace_calls call_object]. rewrite (rebound_echo 6 w). naive_solver.
  Qed.

  (* The manager stores 6 before the suite re-raises 13. An
     exceptional return also writes back the replacement 6. *)
  Lemma rebound_assignment w :
    transition_at (matched rebound_with (13::rebound_args))
      w (assigned_slots,rebound_answer suppress) w.
  Proof.
    apply (scope_completed_at (ctx caught) (inside Stmt.Raise)
      (inside (return_argument "echo" "err")) (Some 0) _ (13::rebound_args)
      w 46 6 w (6::13::rebound_args) (Raised 13) w (rebound_verdict suppress) w
      (6::13::rebound_args,rebound_answer suppress) w).
    - eapply chain_success_at with (value:=42) (mid:=w).
      + exact (@loaded_local string String.string_dec link_world nat rebound_api catch_table caught assigned_names
          (13::rebound_args) "manager" 42 w eq_refl).
      + apply rebound_enter.
    - intros out t. by apply raise_same.
    - apply rebound_exit.
    - destruct suppress; last done. by apply use_assignment.
  Qed.

  Lemma rebound_cleanup w :
    transition_at (matched rebound_handler (13::rebound_args))
      w (assigned_slots,rebound_answer suppress) w.
  Proof.
    unfold rebound_handler. rewrite evaluate_finally.
    apply (finally_at ResumeExit _ _ _ _ assigned_slots (rebound_answer suppress) w
      (assigned_slots,Returned 6) w).
    - apply rebound_assignment.
    - by apply use_assignment.
  Qed.

  Theorem rebound_exact w :
    transition_at (rebound_action suppress rebound_args) w (rebound_result suppress) w.
  Proof.
    eapply recovered_at with (e:=13) (ys:=rebound_args) (u:=w).
    - apply rebound_protected.
    - apply (select_at _ _ _ _ _ _ _ _ _ _ (rebound_test w)).
      exact (arm_at _ 13 rebound_args w 6 rebound_args _ _ (rebound_cleanup w)).
  Qed.
End Trace.
