From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager Errors.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame
  ExpressionProduct FrameControl StackFailure StackProgram ManagerStack ManagerProjection
  ManagerSimple ManagerTrace StatementSlots Statements StatementCheck StatementRecovery
  StatementCalls StatementRaise StatementFinally WithTail CatchSlot CatchDecision CatchPattern
  CatchJobs CatchSource CatchHeap CatchProgram CatchCalls CatchGuards CatchResult CatchLocalTrace
  ReboundProgram ReboundEffects ReboundTrace.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerBounds WithHistory StatementHistory ScopeHistory ReboundBinding
  ReboundMethods CatchHistory FinallyHistory CatchLocalHistory.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Newest import first. Entry retains 6 and exit retains 13.
   Only suppression adds a continuation between exit and cleanup. *)
Definition continuation_cost (suppress : bool) := if suppress then 1 else 0.
Definition rebound_prefix (suppress : bool) (log : list nat) :=
  if suppress then 6::13::6::log else 13::6::log.
Definition rebound_log suppress log := 6::rebound_prefix suppress log.

Section Trace.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable suppress : bool.
  Local Notation api := (rebound_effective ptr syms).
  Local Notation ctx := (rebound_context ptr syms suppress).
  Local Notation sem t names := (evaluate_statement api ctx catch_table t names).
  Local Notation body := (sem catch_scope rebound_names (return_argument "fail" "manager")).
  Local Notation arms := (clauses_effect api ctx catch_table inactive_unavailable
    rebound_policy_at catch_scope rebound_names).
  Local Notation matched := (sem caught assigned_names).
  Local Notation inside := (sem caught ("err"::assigned_names)).
  Local Notation target :=
    (statement_expression (api caught) catch_table rebound_names (Expr.Return rebound_guard)).
  Local Notation header :=
    (statement_expression (api caught) catch_table assigned_names (Expr.Return (Expr.Local "manager"))).
  Local Notation hist := (history syms).

  Lemma rebound_match_history w log :
    hist (test_catch (rebound_policy_at caught) 13 target rebound_args)
      (w,log) 0 (Returned true) (w,log).
  Proof.
    apply (history_chain _ _ _ _ 0 (Returned 31) (w,log) 0).
    - apply history_local. intros σ.
      exact (@loaded_local string String.string_dec rebound_memory nat api catch_table caught
        rebound_names rebound_args "kind" 31 ((w,log),σ) eq_refl).
    - apply history_overlay_decision.
      apply (match_valid (rebound_policy caught) 13 31 w [31]); first done. constructor. done.
  Qed.

  Lemma assigned_use s names xs w log :
    fetch "echo" (zip names (body_inputs xs)) = Some (ObjectValue 8) ->
    fetch "err" (zip names (body_inputs xs)) = Some (ObjectValue 6) ->
    hist (sem s names (return_argument "echo" "err") xs)
      (w,log) 1 (xs,Returned 6) (w,6::log).
  Proof.
    intros Hf Hx. exact (@history_return_call string String.string_dec (link_world * list nat)%type
      unit nat _ _ syms api ctx catch_table s names "echo" "err" xs 8 6
      _ _ _ _ Hf Hx (nested_echo ptr syms w 6 log)).
  Qed.

  Lemma rebound_open_history w log :
    hist (chain (header (13::rebound_args)) (enter_context (ctx caught)))
      (w,log) 1 (Returned (46,6)) (w,6::log).
  Proof.
    apply (history_chain _ _ _ _ 0 (Returned 42) (w,log) 1).
    - apply history_local. intros σ.
      exact (@loaded_local string String.string_dec rebound_memory nat api catch_table caught
        assigned_names (13::rebound_args) "manager" 42 ((w,log),σ) eq_refl).
    - apply nested_entry.
  Qed.

  Lemma rebound_scope_history w log :
    hist (matched rebound_with (13::rebound_args))
      (w,log) 1 (assigned_slots,rebound_answer suppress) (w,rebound_prefix suppress log).
  Proof.
    enough (hist (matched rebound_with (13::rebound_args))
      (w,log) (Nat.max 1 (Nat.max 0 (Nat.max 1 (continuation_cost suppress))))
      (assigned_slots,rebound_answer suppress) (w,rebound_prefix suppress log)) as Hscope.
    { by destruct suppress. }
    refine (history_scope_success syms (ctx caught) (inside Stmt.Raise)
      (inside (return_argument "echo" "err")) (Some 0) (header (13::rebound_args)) (13::rebound_args)
      _ 1 46 6 (w,6::log) 0 (6::13::rebound_args) (Raised 13) (w,6::log)
      1 (rebound_verdict suppress) (w,13::6::log) (continuation_cost suppress)
      (6::13::rebound_args,rebound_answer suppress) (w,rebound_prefix suppress log) _ _ _ _).
    - apply rebound_open_history.
    - apply history_local. intros σ r u. by apply raise_same.
    - apply nested_exit.
    - destruct suppress; first by apply assigned_use.
      by apply history_local.
  Qed.

  Lemma rebound_arm_history w log :
    hist (arms 13 rebound_arms rebound_args)
      (w,log) 1 (rebound_result suppress) (w,rebound_log suppress log).
  Proof.
    apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ (rebound_match_history w log)).
    apply (history_arm syms (matched rebound_handler) _ _ _ _ 6).
    unfold rebound_handler. rewrite evaluate_finally.
    exact (history_finally syms ResumeExit (matched rebound_with)
      (λ prior, sem (exit_stack caught prior) assigned_names (return_argument "echo" "err"))
      (13::rebound_args) _ _ _ _ _ _ _ _ (rebound_scope_history w log)
      (assigned_use _ assigned_names assigned_slots w _ eq_refl eq_refl)).
  Qed.

  Theorem rebound_history w log :
    hist (rebound_concrete ptr syms suppress rebound_args)
      (w,log) 1 (rebound_result suppress) (w,rebound_log suppress log).
  Proof.
    have Hfirst := @history_return_call string String.string_dec (link_world * list nat)%type
      unit nat _ _ syms api ctx catch_table catch_scope rebound_names "fail" "manager"
      rebound_args 14 42 _ _ _ _ eq_refl eq_refl (first_failure ptr syms w log).
    exact (history_attempt syms body (λ e, arms e rebound_arms) rebound_args
      _ _ _ _ 1 _ _ Hfirst (rebound_arm_history w log)).
  Qed.
End Trace.
