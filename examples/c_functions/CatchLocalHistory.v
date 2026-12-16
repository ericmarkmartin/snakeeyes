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
From SnakeEyes.Palladium Require Import StatementFinally CatchSlot CatchLocal CatchLocalTrace.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Recording calls and clearing a local commute. This rule only
   removes the temporary slot, preserving the clause's final result. *)
Lemma history_arm {W Id} syms (body : local_effect (W*state) Id Id Id) e xs w n y ys r u :
  history syms (body (e::xs)) w n (y::ys,r) u ->
  history syms (arm_effect true e body xs) w n (ys,r) u.
Proof.
  intros H. exact (history_map syms _ (close_slots None) (arm_effect true e body xs)
    w w _ _ _ (λ _ _ _,iff_refl _) H).
Qed.

Definition bound_log c (log : list nat) :=
  match c with
  | GiveBack => 13::13::31::log
  | FailedUse | FailedCleanup => 13::31::log
  | PropagateAgain => 13::30::32::log
  | FailedPropagation => 30::32::log
  | NeitherTarget => 32::32::log
  end.

Section Runs.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api := (catch_effective ptr syms).
  Local Notation model := (catch_context ptr syms).
  Local Notation sem t names := (evaluate_statement api model catch_table t names).
  Local Notation clause := (sem caught extended_names).
  Local Notation body := (sem catch_scope bound_names protected_local).
  Local Notation arms := (clauses_effect api model catch_table inactive_unavailable
    catch_policy_at catch_scope bound_names).
  Local Notation cleanup prior := (sem (exit_stack caught prior)
    extended_names (return_argument "cleanup" "err")).
  Local Notation hist := (history syms).

  Lemma final_inspection c prior w log :
    hist (cleanup prior (extended_args c)) (w,log) (guard_slots (cleanup_id c))
      (extended_args c,cleanup_reply c prior) (cleanup_after c prior w,guard_log (cleanup_id c) 13 log).
  Proof.
    exact (method_return_for ptr syms extended_names (exit_stack caught prior) (extended_args c)
      "cleanup" "err" (cleanup_id c) 13 w log eq_refl eq_refl).
  Qed.

  Lemma used_local c log :
    hist (arm_effect true 13 (clause use_local) (bound_args c)) (unlinked,log)
      (Nat.max (guard_slots (use_id c)) (guard_slots (cleanup_id c)))
      (bound_args c,resume_local c (use_reply c))
      (cleanup_after c (use_reply c) (use_after c),guard_log (cleanup_id c) 13
        (guard_log (use_id c) 13 log)).
  Proof.
    apply (history_arm syms _ _ _ _ _ 13).
    unfold use_local. rewrite evaluate_finally.
    exact (history_finally syms ResumeExit (clause (return_argument "use" "err"))
      (λ prior, cleanup prior) _ _ _ _ _ _ _ _ _
      (method_return_for ptr syms extended_names caught (extended_args c)
        "use" "err" (use_id c) 13 unlinked log eq_refl eq_refl)
      (final_inspection c _ _ _)).
  Qed.

  Lemma raised_local c log :
    hist (arm_effect true 13 (clause propagate_local) (bound_args c)) (unlinked,log)
      (guard_slots (cleanup_id c)) (bound_args c,resume_local c (Raised 13))
      (cleanup_after c (Raised 13) unlinked,guard_log (cleanup_id c) 13 log).
  Proof.
    apply (history_arm syms _ _ _ _ _ 13).
    unfold propagate_local. rewrite evaluate_finally.
    refine (history_finally syms ResumeExit (clause Stmt.Raise)
      (λ prior, cleanup prior) (extended_args c) _ 0 (extended_args c)
      (Raised 13) _ _ _ _ _ (final_inspection c (Raised 13) unlinked log)).
    apply history_local. intros σ r u. by apply raise_same.
  Qed.

  Lemma bindings_history c log :
    hist (arms 13 match_target (bound_args c)) (unlinked,log)
      1 (bound_result c) (bound_after c,bound_log c log).
  Proof.
    have Hfirst := guard_history_for ptr syms bound_names (bound_args c)
      "probe" "target" 8 (target_type c) log eq_refl eq_refl.
    have Hbase := guard_history_for ptr syms bound_names (bound_args c)
      "probe" "base" 8 (base_type c) (target_type c::log) eq_refl eq_refl.
    have Huse := used_local c (target_type c::log).
    have Hraise := raised_local c (base_type c::target_type c::log).
    apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ Hfirst).
    destruct c; try exact Huse.
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ Hbase). exact Hraise.
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 0 _ _ Hbase). exact Hraise.
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 0 _ _ Hbase).
      apply history_local. intros σ r u. by apply raise_same.
  Qed.

  Theorem bound_history c log :
    hist (catch_effect ptr syms bound_names bound_source (bound_args c)) (unlinked,log)
      1 (bound_result c) (bound_after c,bound_log c log).
  Proof.
    have Hfirst := method_return_for ptr syms bound_names catch_scope
      (bound_args c) "fail" "x" 14 6 unlinked log eq_refl eq_refl.
    exact (history_attempt syms body (λ e, arms e match_target) (bound_args c)
      _ _ _ _ 1 _ _ Hfirst (bindings_history c log)).
  Qed.
End Runs.
