From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionProduct ExpressionFrame
  FrameControl StackProgram PrivateExample GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps
  ManagerTrace ManagerReductions ManagerSimple ManagerStack ManagerProjection
  StatementSlots StatementFinally Statements StatementRecovery StatementCalls WithTail ShadowProgram ShadowResult
  RescueProgram FinallyProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerCallbacks ManagerBounds ManagerRetains ManagerReduction ManagerHistory
  StatementBindings StatementHistory StatementMethods ShadowHistory RescueHistory.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The suspended result is a logical root, requiring no native stack
   storage. Each C callback in the body has returned before cleanup
   begins, including the case in which its answer was abandoned. *)
Section Finally.
  Context {W Id A E : Type}.
  Local Notation V := (W * state)%type.
  Local Notation output := (local_result Id A E).
  Variable syms : symbols.
  Variable mode : cleanup_mode.
  Variable body : local_effect V Id A E.
  Variable cleanup : api_result A E -> local_effect V Id A E.

  Lemma history_finally xs w n ys prior mid k current after :
    history syms (body xs) w n (ys,prior) mid ->
    history syms (cleanup prior ys) mid k current after ->
    history syms (guaranteed mode body cleanup xs) w (Nat.max n k)
      (final_slots mode prior current) after.
  Proof.
    intros Hb Hc.
    pose (resume := λ (a : output) z out t, ∃ r, cleanup a.2 a.1 z r t ∧ out = final_slots mode a.2 r).
    apply (history_redirect _ _ (then_history (body xs) resume) _ w).
    - intros σ r t. split.
      + intros (zs & reason & mid' & last & Hfirst & Hlast & ->).
        exists (zs,reason),mid'. split; first done. by exists last.
      + intros ([zs reason] & mid' & Hfirst & last & Hlast & ->).
        by exists zs,reason,mid',last.
    - apply (history_compose _ _ _ _ _ _ _ _ _ _ Hb).
      exact (history_map syms _ (final_slots mode prior) (resume (ys,prior))
        mid mid _ _ _ (λ _ _ _,iff_refl _) Hc).
  Qed.
End Finally.

Definition cleanup_slots form (reject : bool) :=
  match form with RecoverAgain => 1 | _ => slot_count (negb reject) end.
Definition cleanup_log form (reject : bool) x log :=
  match form with
  | RecoverAgain => x :: log
  | _ => saved_log (negb reject) (final_argument form x) log
  end.
Definition final_capacity form fails reject w :=
  Nat.max (protected_slots fails w) (cleanup_slots form reject).
Definition final_log form fails reject w log :=
  cleanup_log form reject (last_value fails w) (protected_log fails w log).

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api f := (local_expressions ptr syms f).
  Local Notation model f := (local_context ptr syms f).
  Local Notation sem f s :=
    (evaluate_statement (api f) (model f) shadow_table s rescue_names).
  Local Notation hist := (history syms).
  Local Notation frame r x := (rescue_slots r x).

  Lemma cleanup_retry fails reject s x arg y log :
    fetch arg (zip rescue_names (body_inputs (frame reject x))) = Some (ObjectValue y) ->
    hist (sem fails s (Stmt.End (return_call "retry" arg)) (frame reject x))
      (Replaced,log) (slot_count (negb reject)) (frame reject x,dynamic_retry reject s y)
      (Replaced,saved_log (negb reject) y log).
  Proof.
    intros Harg.
    apply (@history_return_call string String.string_dec (access_state * list nat)%type unit nat _ _
      syms (api fails) (model fails) shadow_table s rescue_names "retry" arg
      (frame reject x) (rescue_callee reject) y (Replaced,log) (slot_count (negb reject))
      (dynamic_retry reject s y) (Replaced,saved_log (negb reject) y log) eq_refl Harg).
    destruct reject; [apply rejection_history|apply echo_history].
  Qed.

  Lemma cleanup_history form fails reject s x log :
    hist (sem fails s (Stmt.tail (final_clause form)) (frame reject x))
      (Replaced,log) (cleanup_slots form reject) (final_current form reject s x)
      (Replaced,cleanup_log form reject x log).
  Proof.
    destruct form.
    - exact (cleanup_retry fails reject s x "x" x log eq_refl).
    - exact (cleanup_retry fails reject s x "echo" 8 log eq_refl).
    - pose (recover := λ e, sem fails (push_frame (Some e) s) shadow_echo).
      destruct reject.
      + apply (history_attempt syms (sem fails s rescue_handler) recover (frame true x)
          _ _ _ _ 1 _ _ (cleanup_retry fails true s x "x" x log eq_refl)).
        apply (@history_return_call string String.string_dec (access_state * list nat)%type unit nat _ _
          syms (api fails) (model fails) shadow_table (push_frame (Some (scoped_error s)) s)
          rescue_names "echo" "x" (frame true x) 8 x (Replaced,log) 1
          (Returned x) (Replaced,x::log) eq_refl eq_refl).
        apply echo_history.
      + apply (history_attempt syms (sem fails s rescue_handler) recover (frame false x)
          _ _ _ _ 0 _ _ (cleanup_retry fails false s x "x" x log eq_refl)).
        by apply history_local.
  Qed.

  Theorem final_history form fails reject w log :
    hist (sem fails outer_scope (final_source form) (rescue_args reject))
      (w,log) (final_capacity form fails reject w) (final_result form fails reject w)
      (Replaced,final_log form fails reject w log).
  Proof.
    have Hb := protected_history ptr syms fails reject w log. rewrite protected_slots_exit in Hb.
    unfold final_source. rewrite evaluate_finally.
    exact (history_finally syms (Stmt.mode (final_clause form)) (sem fails outer_scope rescue_body)
      (λ prior, sem fails (exit_stack outer_scope prior) (Stmt.tail (final_clause form)))
      (rescue_args reject) _ _ _ _ _ _ _ _ Hb
      (cleanup_history form fails reject _ (last_value fails w) (protected_log fails w log))).
  Qed.
End History.

Lemma bounded_final form fails reject w : final_capacity form fails reject w ≤ 1.
Proof. by destruct form,fails,reject,w as [[]|]; repeat constructor. Qed.
