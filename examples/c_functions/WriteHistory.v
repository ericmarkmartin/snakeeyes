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
From SnakeEyes.Palladium Require Import StatementFinally CatchSlot NestedCatch NestedCatchRuns NestedCatchProgram NestedCatchTrace StatementAssign AssignProgram AssignTrace.
From SnakeEyes.Examples.CFunctions Require Import CatchLocalHistory NestedHandler AssignHistory.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition transform_log c (log : list nat) :=
  match failure_at c with
  | InTransform => log
  | InUse => 13::log
  | NoFailure => 13::13::13::log
  end.
Definition recovery_log c (log : list nat) :=
  if handles_second c then transformed c::39::log else 31::log.
Definition transform_room c := match failure_at c with InTransform => 0 | _ => 1 end.
Definition update_log c log := transform_log c (13::log).
Definition after_use c log :=
  match failure_at c with
  | NoFailure => update_log c log
  | _ => recovery_log c (update_log c log)
  end.
Definition write_log c log := after_use c (31::log).

Section Program.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api := (catch_effective ptr syms).
  Local Notation model := (catch_context ptr syms).
  Local Notation sem := (suite_effect api model catch_table inactive_unavailable catch_policy_at).
  Local Notation cases := (handler_effect api model catch_table inactive_unavailable catch_policy_at).
  Local Notation stage := (sem caught prepared_names).
  Local Notation body := (sem caught write_caught_names).
  Local Notation hist := (history syms).
  Local Notation expr names s fn arg := (statement_expression (api s) catch_table names
    (return_call fn arg)).
  Local Notation test := (test_catch (catch_policy_at inside_inner) 17
    (expr write_caught_names inside_inner "echo" "kind")).

  Lemma rhs_history (names : list string) s xs fn arg f x w log :
    fetch fn (zip names (body_inputs xs)) = Some (ObjectValue f) ->
    fetch arg (zip names (body_inputs xs)) = Some (ObjectValue x) ->
    hist (expr names s fn arg xs) (w,log) (guard_slots f) (call_answer s f x)
      (call_after s f w,guard_log f x log).
  Proof.
    intros Hf Hx.
    refine (history_redirect _ _ _ _ _ _ _ _ _ (guard_history ptr syms s f x w log)).
    intros σ r t. exact (invoking_local api catch_table s names xs fn arg f x _ r t Hf Hx).
  Qed.

  Lemma use_history c log :
    failure_at c ≠ InTransform ->
    hist (stage use_current (13::13::write_slots c 13)) (unlinked,log)
      (guard_slots (use_object c)) (13::13::written c,write_attempt c)
      (write_after c,if bool_decide (use_object c = 8) then 13::13::log else log).
  Proof.
    have Hrhs := rhs_history prepared_names caught (13::13::write_slots c 13)
      "use" "current" (use_object c) 13 unlinked log eq_refl eq_refl.
    have Hreturn := method_return_for ptr syms prepared_names caught (13::13::write_slots c 13)
      "echo" "current" 8 13 unlinked (13::log) eq_refl eq_refl.
    destruct c as [[] catches same]; intros H; first done.
    - exact (history_failed_store syms _ _ _ _ _ _ 17 _ Hrhs).
    - exact (history_store syms _ _ _ _ _ _ 13 _ 1 _ _ Hrhs Hreturn).
  Qed.

  Lemma transform_history c log :
    hist (stage replace_current (13::13::write_args c)) (unlinked,log)
      (transform_room c) (13::13::written c,write_attempt c)
      (write_after c,transform_log c log).
  Proof.
    have Hrhs := rhs_history prepared_names caught (13::13::write_args c)
      "transform" "saved" (transform_id c) 13 unlinked log eq_refl eq_refl.
    have Hnext := use_history c (13::log).
    destruct c as [[] catches same].
    - exact (history_failed_store syms _ _ _ _ _ _ 17 _ Hrhs).
    - exact (history_store syms _ _ _ _ _ _ 13 _ 0 _ _ Hrhs (Hnext ltac:(done))).
    - exact (history_store syms _ _ _ _ _ _ 13 _ 1 _ _ Hrhs (Hnext ltac:(done))).
  Qed.

  Lemma save_history c log :
    hist (body save_current (13::write_args c)) (unlinked,log)
      1 (13::written c,write_attempt c) (write_after c,update_log c log).
  Proof.
    have Hrhs := rhs_history write_caught_names caught (13::write_args c)
      "echo" "err" 8 13 unlinked log eq_refl eq_refl.
    have Hnext := transform_history c (13::log).
    destruct c as [[] catches same];
      exact (history_store syms _ _ _ _ _ _ 13 _ _ _ _ Hrhs Hnext).
  Qed.

  Lemma write_test_history c log :
    hist (test (13::written c)) (layered_after,log) 1 (Returned (handles_second c))
      (layered_after,second_type c::log).
  Proof.
    have Hprobe := rhs_history write_caught_names inside_inner (13::written c)
      "echo" "kind" 8 (second_type c) layered_after log eq_refl eq_refl.
    apply (history_chain syms _ _ _ _ _ _ 0 _ _ Hprobe).
    apply history_overlay_decision. intros out u.
    split; [by destruct c as [a [] b]; intros [_ H]|by destruct c as [a [] b]; intros H; split].
  Qed.

  Lemma recovery_history c log :
    hist (cases inside_inner write_caught_names 17 recover_current (13::written c))
      (layered_after,log) 1
      (13::written c,if handles_second c then Returned (transformed c) else Raised 17)
      (layered_after,recovery_log c log).
  Proof.
    have Hguard := write_test_history c log.
    have Hreturn := method_return_for ptr syms write_caught_names inside_inner (13::written c)
      "echo" "current" 8 (transformed c) layered_after (39::log) eq_refl eq_refl.
    destruct c as [step [] same].
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ Hguard). exact Hreturn.
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 0 _ _ Hguard).
      apply history_local. intros σ r u. by apply raise_same.
  Qed.

  Lemma handle_history c log :
    hist (body write_inner (13::write_args c)) (unlinked,log)
      1 (13::written c,write_reply c) (write_after c,after_use c log).
  Proof.
    have Hwork := save_history c log. have Hnext := recovery_history c (update_log c log).
    destruct c as [[] catches same].
    - exact (history_attempt syms _ _ _ _ _ _ _ 1 _ _ Hwork Hnext).
    - exact (history_attempt syms _ _ _ _ _ _ _ 1 _ _ Hwork Hnext).
    - apply (history_attempt syms _ _ _ _ _ _ _ 0 _ _ Hwork). by apply history_local.
  Qed.

  Theorem write_history c log :
    hist (generated_effect ptr syms write_names write_source (write_args c))
      (unlinked,log) 1 (write_result c) (write_after c,write_log c log).
  Proof.
    have Hraise := method_return_for ptr syms write_names catch_scope (write_args c)
      "fail" "current" 14 (initial_current c) unlinked log eq_refl eq_refl.
    apply (history_attempt syms (sem catch_scope write_names write_start)
      (λ e, cases (push_frame (Some e) catch_scope) write_names e write_handlers)
      (write_args c) _ _ _ _ 1 _ _ Hraise).
    have Hguard := guard_history_for ptr syms write_names (write_args c)
      "echo" "first" 8 31 log eq_refl eq_refl.
    apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ Hguard).
    exact (history_arm syms _ 13 (write_args c) _ _ 13 (written c) _ _
      (handle_history c (31::log))).
  Qed.
End Program.
