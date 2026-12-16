From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionProduct ExpressionFrame
  FrameControl StackProgram PrivateExample GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps
  ManagerTrace ManagerReductions ManagerSimple ManagerStack ManagerProjection
  StatementSlots StatementFinally StatementRaise Statements StatementRecovery StatementCalls WithTail ShadowProgram ShadowResult
  RescueProgram RaiseProgram RaiseResult.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerCallbacks ManagerBounds ManagerRetains ManagerReduction ManagerHistory
  StatementBindings StatementHistory StatementMethods ShadowHistory RescueHistory FinallyHistory.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api f := (local_expressions ptr syms f).
  Local Notation model f := (local_context ptr syms f).
  Local Notation sem f s :=
    (evaluate_statement (api f) (model f) shadow_table s rescue_names).
  Local Notation hist := (history syms).
  Local Notation handled e := (push_frame (Some e) outer_scope).

  (* Re-raising does not call C or change the increment log. The
     native retry can still leave a lasting effect if its answer
     is abandoned. *)
  Lemma raised_retry_history fails reject e x log :
    hist (sem fails (handled e) reraise_tail (rescue_slots reject x))
      (Replaced,log) (slot_count (negb reject))
      (rescue_slots reject x,Raised (retried_error reject e))
      (Replaced,saved_log (negb reject) x log).
  Proof.
    unfold reraise_tail. rewrite evaluate_finally.
    rewrite -(Nat.max_0_r (slot_count (negb reject))).
    apply (history_finally syms OverrideExit (sem fails (handled e) rescue_handler)
      (λ prior, sem fails (exit_stack (handled e) prior) Stmt.Raise) (rescue_slots reject x)
      _ _ _ _ _ 0 (rescue_slots reject x,Raised (retried_error reject e)) _
      (retry_history ptr syms fails reject e x log)).
    apply history_local. intros σ r u. apply raise_same, retry_active.
  Qed.

  Theorem reraise_history fails reject w log :
    hist (sem fails outer_scope reraise_source (rescue_args reject)) (w,log)
      (rescue_capacity fails reject w) (reraise_result fails reject w)
      (Replaced,rescue_log fails reject w log).
  Proof.
    apply (history_attempt syms (sem fails outer_scope rescue_body)
      (λ e, sem fails (handled e) reraise_tail) (rescue_args reject)
      _ _ _ _ (recovery_slots reject w) _ _ (protected_history ptr syms fails reject w log)).
    destruct w as [[]|].
    - exact (raised_retry_history fails reject 11 13 log).
    - by apply history_local.
    - exact (raised_retry_history fails reject 13 (if fails then 13 else 6) (inner_log fails log)).
  Qed.
End History.
