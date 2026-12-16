From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager Errors.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame
  FrameControl StackFailure StatementSlots Statements StatementCheck StatementRecovery
  StatementCalls StatementRaise CatchDecision CatchPattern CatchJobs CatchSource CatchHeap
  CatchProgram CatchCalls CatchGuards CatchResult.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerBounds WithHistory StatementHistory CatchBindings CatchHistory FinallyHistory.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import StatementFinally CatchSlot NestedCatch NestedCatchRuns NestedCatchProgram NestedCatchTrace.
From SnakeEyes.Examples.CFunctions Require Import CatchLocalHistory NestedHandler.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Newest retained id first. The outer guard retains 31, the
   nested test retains the second target. Echo sees 17 exactly on
   a hit, and cleanup may observe 13 even while 17 propagates. *)
Definition second_log kind (log : list nat) :=
  let guards := second_id kind::log in
  if second_matches kind then 17::guards else guards.
Definition cleanup_log mode (log : list nat) :=
  match mode with ResumeExit => 13::log | OverrideExit => log end.
Definition layered_log mode kind log := cleanup_log mode (second_log kind (31::log)).

Section Calls.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api := (catch_effective ptr syms).
  Local Notation model := (catch_context ptr syms).
  Local Notation sem := (suite_effect api model catch_table inactive_unavailable catch_policy_at).
  Local Notation arms := (handler_effect api model catch_table inactive_unavailable catch_policy_at).
  Local Notation hist := (history syms).
  Local Notation expr := (statement_expression (api inside_inner) catch_table outer_names
    (Expr.Return inner_guard)).
  Local Notation tests := (test_catch (catch_policy_at inside_inner) 17 expr).
  Local Notation second := (Suite.Guard inner_guard (Some "inner") inner_arm Suite.Escape).
  Local Notation cleanup mode r :=
    (sem (exit_stack caught r) outer_names (layered_cleanup mode)).

  Lemma second_guard_history kind log :
    hist (tests (with_outer kind)) (layered_after,log) 1 (Returned (second_matches kind))
      (layered_after,second_id kind::log).
  Proof.
    have Htarget : hist (expr (with_outer kind)) (layered_after,log) 1
        (Returned (second_id kind)) (layered_after,second_id kind::log).
    { refine (history_redirect _ _ _ _ _ _ _ _ _
        (guard_history ptr syms inside_inner 8 (second_id kind) layered_after log)).
      intros σ r t.
      exact (invoking_local api catch_table inside_inner outer_names (with_outer kind)
        "echo" "second" 8 (second_id kind) _ r t eq_refl eq_refl). }
    apply (history_chain syms _ _ _ _ _ _ 0 _ _ Htarget).
    apply history_overlay_decision. intros out u.
    split; [by destruct kind; intros [_ H]|by destruct kind; intros H; split].
  Qed.

  Lemma second_arm_history kind log :
    hist (arms inside_inner outer_names 17 second (with_outer kind)) (layered_after,log) 1
      (with_outer kind,inner_answer kind) (layered_after,second_log kind log).
  Proof.
    have Hguard := second_guard_history kind log.
    unfold inner_answer,second_log. destruct (second_matches kind).
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ Hguard).
      apply (history_arm syms _ _ _ _ _ 17).
      exact (method_return_for ptr syms inner_names inside_inner (with_inner kind)
        "echo" "inner" 8 17 layered_after (second_id kind::log) eq_refl eq_refl).
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 0 _ _ Hguard).
      apply history_local. intros σ r t. by apply raise_same.
  Qed.

  Lemma inner_try_history kind log :
    hist (sem caught outer_names inner_source (with_outer kind)) (unlinked,log) 1
      (with_outer kind,inner_answer kind) (layered_after,second_log kind log).
  Proof.
    have Hfail := method_return_for ptr syms outer_names caught (with_outer kind)
      "fail" "outer" 14 13 unlinked log eq_refl eq_refl.
    exact (history_attempt syms (sem caught outer_names inner_subject)
      (λ e, arms (push_frame (Some e) caught) outer_names e second)
      (with_outer kind) _ _ _ _ 1 _ _ Hfail (second_arm_history kind log)).
  Qed.

  Lemma inner_leave_history mode kind log :
    hist (cleanup mode (inner_answer kind) (with_outer kind)) (layered_after,log)
      (match mode with ResumeExit => 1 | OverrideExit => 0 end)
      (with_outer kind,cleanup_answer mode kind) (layered_after,cleanup_log mode log).
  Proof.
    destruct mode.
    - exact (method_return_for ptr syms outer_names (exit_stack caught (inner_answer kind))
        (with_outer kind) "echo" "outer" 8 13 layered_after log eq_refl eq_refl).
    - apply history_local. intros σ r u. by apply raise_same, restored_for_cleanup.
  Qed.

  Lemma outer_arm_history mode kind log :
    hist (arm_effect true 13 (sem caught outer_names
      (Suite.Finally mode inner_source (layered_cleanup mode))) (layered_args kind))
      (unlinked,log) 1 (layered_result mode kind) (layered_after,cleanup_log mode (second_log kind log)).
  Proof.
    apply (history_arm syms _ _ _ _ _ 13).
    have Hrun := history_finally syms mode (sem caught outer_names inner_source)
      (λ r, cleanup mode r) (with_outer kind) _ _ _ _ _ _ _ _ (inner_try_history kind log)
      (inner_leave_history mode kind (second_log kind log)).
    by destruct mode,kind.
  Qed.

  Theorem layered_history mode kind log :
    hist (generated_effect ptr syms layered_names (layered_source mode) (layered_args kind))
      (unlinked,log) 1 (layered_result mode kind) (layered_after,layered_log mode kind log).
  Proof.
    have Hfail := method_return_for ptr syms layered_names catch_scope (layered_args kind)
      "fail" "x" 14 6 unlinked log eq_refl eq_refl.
    apply (history_attempt syms (sem catch_scope layered_names outer_subject)
      (λ e, arms (push_frame (Some e) catch_scope) layered_names e
        (Suite.Guard outer_guard (Some "outer")
          (Suite.Finally mode inner_source (layered_cleanup mode)) Suite.Escape))
      (layered_args kind) _ _ _ _ 1 _ _ Hfail).
    have Hguard := guard_history_for ptr syms layered_names (layered_args kind)
      "echo" "first" 8 31 log eq_refl eq_refl.
    apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ Hguard).
    exact (outer_arm_history mode kind (31::log)).
  Qed.
End Calls.
