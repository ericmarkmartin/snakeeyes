From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionProduct ExpressionFrame
  FrameControl StackProgram PrivateExample GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps
  ManagerTrace ManagerReductions ManagerSimple ManagerStack ManagerProjection
  StatementSlots Statements StatementRecovery StatementCalls WithTail ShadowProgram ShadowResult RescueProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerCallbacks ManagerBounds ManagerRetains ManagerReduction ManagerHistory
  StatementBindings StatementHistory StatementMethods.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition inner_log (fails : bool) (log : list nat) :=
  if fails then log else 6::log.
Definition shadow_log fails (abort : bool) log :=
  if abort then log else retained_value fails :: 13 :: inner_log fails log.
Definition shadow_slots (abort : bool) := if abort then 0 else 1.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api f := (local_expressions ptr syms f).
  Local Notation model f := (local_context ptr syms f).
  Local Notation sem f := (local_semantics ptr syms f).
  Local Notation actual f := (model f outer_scope).
  Local Notation hist := (history syms).
  Local Notation outer := ("x"::shadow_names).
  Local Notation entered := [2;2;12;8].

  Lemma echo_local fails names xs x log :
    fetch "echo" (zip names (body_inputs xs)) = Some (ObjectValue 8) ->
    fetch "x" (zip names (body_inputs xs)) = Some (ObjectValue x) ->
    hist (sem fails names shadow_echo xs) (Replaced,log) 1 (xs,Returned x) (Replaced,x::log).
  Proof.
    intros Hf Hx.
    apply (history_return_call syms (api fails) (model fails) shadow_table outer_scope
      names "echo" "x" xs 8 x _ _ _ _ Hf Hx). apply echo_history.
  Qed.

  (* The inner entry can raise before assigning x. In the other
     case the result of Echo is abandoned on exit failure, but
     both its increment and the assignment to x have happened. *)
  Lemma inner_history fails log :
    hist (sem fails outer shadow_inner entered) (Replaced,log) (slot_count (negb fails))
      (retained_value fails :: shadow_args,Raised 13) (Replaced,inner_log fails log).
  Proof.
    destruct fails.
    - apply history_no_entry. intros σ.
      exact (opening_at ptr syms true outer entered Replaced log σ eq_refl).
    - apply (history_opened syms (actual false) _ _ (Some 0) _ entered
        (Replaced,log) 14 6 (Replaced,log)
        1 (6::entered) (Returned 6) (Replaced,6::log)
        0 (Raised 13) (Replaced,6::log) 0 (6::entered,Raised 13)).
      + intros σ. exact (opening_at ptr syms false outer entered Replaced log σ eq_refl).
      + by apply echo_local.
      + exact (exit_history ptr syms false Replaced (Returned 6) (6::log)).
      + by apply history_local.
  Qed.

  Lemma resumed_history fails log :
    hist (sem fails shadow_names shadow_source shadow_args)
      (Installed false,log) 1 (shadow_answer fails) (Replaced,shadow_log fails false log).
  Proof.
    have Hroom : Nat.max (slot_count (negb fails)) (Nat.max 1 1) = 1 by destruct fails.
    rewrite -Hroom.
    apply (history_opened syms (actual fails) _ _ (Some 1) _ shadow_args
      (Installed false,log) 5 2 (Replaced,log)
      (slot_count (negb fails)) (retained_value fails::shadow_args)
      (Raised 13) (Replaced,inner_log fails log)
      1 (Returned Suppressed) (Replaced,13::inner_log fails log)
      1 (retained_value fails::shadow_args,Returned (retained_value fails))).
    - intros σ. exact (opening_at ptr syms fails shadow_names shadow_args
        (Installed false) log σ eq_refl).
    - apply inner_history.
    - exact (exit_history ptr syms fails (Installed false) (Raised 13) (inner_log fails log)).
    - by apply echo_local.
  Qed.

  Theorem shadow_history fails abort log :
    hist (sem fails shadow_names shadow_source shadow_args) (Installed abort,log)
      (shadow_slots abort) (shadow_result fails abort) (Replaced,shadow_log fails abort log).
  Proof.
    destruct abort; last apply resumed_history.
    apply history_no_entry. intros σ.
    exact (opening_at ptr syms fails shadow_names shadow_args (Installed true) log σ eq_refl).
  Qed.
End History.
