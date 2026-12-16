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
  StatementBindings StatementHistory StatementMethods ShadowHistory.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition protected_log (fails : bool) w (log : list nat) :=
  match w with
  | Installed true => log
  | Installed false => 12::2::log
  | Replaced => inner_log fails log
  end.
Definition protected_slots (fails : bool) w :=
  match w with
  | Installed abort => slot_count (negb abort)
  | Replaced => slot_count (negb fails)
  end.
Definition recovery_slots (reject : bool) w :=
  match w with Installed false => 0 | _ => slot_count (negb reject) end.
Definition rescue_capacity fails reject w :=
  Nat.max (protected_slots fails w) (recovery_slots reject w).
Definition rescue_log (fails reject : bool) w log :=
  let prefix := protected_log fails w log in
  match w with
  | Installed false => prefix
  | Installed true => saved_log (negb reject) 13 prefix
  | Replaced => saved_log (negb reject) (if fails then 13 else 6) prefix
  end.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api f := (local_expressions ptr syms f).
  Local Notation model f := (local_context ptr syms f).
  Local Notation sem f := (local_semantics ptr syms f rescue_names).
  Local Notation actual f := (model f outer_scope).
  Local Notation hist := (history syms).
  Local Notation retry f e := (evaluate_statement (api f) (model f) shadow_table
    (push_frame (Some e) outer_scope) rescue_names rescue_handler).
  Local Notation args r := (rescue_args r).

  Lemma protected_history fails reject w log :
    hist (sem fails rescue_body (args reject)) (w,log) (protected_slots fails w)
      (protected_result fails reject w) (Replaced,protected_log fails w log).
  Proof.
    destruct w as [[]|].
    - apply history_no_entry. intros σ. exact (opening_at ptr syms fails rescue_names
        (args reject) (Installed true) log σ eq_refl).
    - apply (history_opened syms (actual fails) _ _ (Some 1) _ (args reject)
        (Installed false,log) 5 2 (Replaced,log)
        1 (2::args reject) (Returned 2) (Replaced,2::log)
        1 (Returned (Completed 2)) (Replaced,12::2::log) 0 (2::args reject,Returned 2)).
      + intros σ. exact (opening_at ptr syms fails rescue_names (args reject)
          (Installed false) log σ eq_refl).
      + exact (echo_local ptr syms fails ("x"::rescue_names) (2::args reject) 2 log eq_refl eq_refl).
      + exact (exit_history ptr syms fails (Installed false) (Returned 2) (2::log)).
      + by apply history_local.
    - destruct fails.
      + apply history_no_entry. intros σ. exact (opening_at ptr syms true rescue_names
          (args reject) Replaced log σ eq_refl).
      + apply (history_opened syms (actual false) _ _ (Some 1) _ (args reject)
          (Replaced,log) 14 6 (Replaced,log)
          1 (6::args reject) (Returned 6) (Replaced,6::log)
          0 (Raised 13) (Replaced,6::log) 0 (6::args reject,Raised 13)).
        * intros σ. exact (opening_at ptr syms false rescue_names (args reject)
            Replaced log σ eq_refl).
        * exact (echo_local ptr syms false ("x"::rescue_names) (6::args reject) 6 log eq_refl eq_refl).
        * exact (exit_history ptr syms false Replaced (Returned 6) (6::log)).
        * by apply history_local.
  Qed.

  (* The callback runs with a clear indicator on the same C
     participant as the protected suite, using the updated locals
     and preserving the history of any abandoned answer. *)
  Lemma retry_history fails reject e x log :
    hist (retry fails e (rescue_slots reject x)) (Replaced,log) (slot_count (negb reject))
      (rescue_slots reject x,retry_reply reject e x) (Replaced,saved_log (negb reject) x log).
  Proof.
    apply (@history_return_call string String.string_dec (access_state * list nat)%type unit nat _ _
      syms (api fails) (model fails) shadow_table
      (push_frame (Some e) outer_scope) rescue_names "retry" "x"
      (rescue_slots reject x) (rescue_callee reject) x (Replaced,log) (slot_count (negb reject))
      (retry_reply reject e x) (Replaced,saved_log (negb reject) x log) eq_refl eq_refl).
    destruct reject; [apply rejection_history|apply echo_history].
  Qed.

  Theorem rescue_history fails reject w log :
    hist (sem fails rescue_source (args reject)) (w,log) (rescue_capacity fails reject w)
      (rescue_result fails reject w) (Replaced,rescue_log fails reject w log).
  Proof.
    apply (history_attempt syms (sem fails rescue_body) (λ e, retry fails e)
      (args reject) _ _ _ _ (recovery_slots reject w) _ _ (protected_history fails reject w log)).
    destruct w as [[]|].
    - exact (retry_history fails reject 11 13 log).
    - by apply history_local.
    - exact (retry_history fails reject 13 (if fails then 13 else 6) (inner_log fails log)).
  Qed.
End History.

Lemma bounded_rescue fails reject w : rescue_capacity fails reject w ≤ 1.
Proof. by destruct fails,reject,w as [[]|]; repeat constructor. Qed.
