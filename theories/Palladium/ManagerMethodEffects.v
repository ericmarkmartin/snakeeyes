From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack
  ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import StackWP ForcedSteps ForcedStack ForcedCalls
  ManagerStack ManagerSimple ManagerTrace GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps.

Local Notation append := (forced_append _ _ _ _ _ _ _ _ _).
Definition block_response c := native_response (body_ok c) outer_scope 2.
Definition manager_reply c (reason : api_result nat nat) :=
  match reason with
  | Returned _ => native_response (exit_ok c) outer_scope 12
  | Raised e => native_response (exit_ok c) (push_frame (Some e) outer_scope) e
  end.

Section Effects.
  Variable c : manager_case.
  Local Notation p := (manager_program_at c).
  Local Notation model := (stack_context p outer_scope (manager_config c)).
  Local Notation calls t := (call (manager_calls_at c t)).

  Lemma entry_call w : effect_at (calls outer_scope 3 []) w (entry_reply w) Replaced.
  Proof.
    eapply (forced_call (p outer_scope)).
    exact (append (method_enter_steps c outer_scope [] w) (force_finish _ _ _)).
  Qed.

  Lemma block_call w : effect_at (calls outer_scope 7 [2]) w (block_response c) w.
  Proof.
    have Hsel : manager_dispatch c 7 [2] w =
        (if body_ok c then NativeEntry NativeExamples.Echo else OtherEntry) by destruct c.
    eapply (forced_call (p outer_scope)).
    exact (append (method_native_steps c outer_scope 7 2 w _ [] Hsel) (force_finish _ _ _)).
  Qed.

  Lemma exit_call t cls obj tb w :
    effect_at (calls t 5 [cls;obj;tb]) w (native_response (exit_ok c) t obj) w.
  Proof.
    eapply (forced_call (p t)).
    exact (append (method_exit_steps c t cls obj tb [] w) (force_finish _ _ _)).
  Qed.

  Lemma saved_exit_call (r : api_result nat nat) w :
    effect_at (invoke_exit model 5 (exit_args model w r)) w (manager_reply c r) w.
  Proof.
    destruct r as [a|e].
    - exact (exit_call outer_scope 12 12 12 w).
    - exact (exit_call (push_frame (Some e) outer_scope) 18 e 19 w).
  Qed.

  Lemma bind_both w :
    effect_at (capture model 2) w (Returned (3,bound_exit w)) w.
  Proof.
    have Hbind := direct_binding_exact (manager_config c) p outer_scope direct_special.
    eapply (capture_at _ _ _ _ _ w w).
    - intros r u. by rewrite Hbind.
    - intros r u. by rewrite Hbind.
    - done.
  Qed.

  Lemma activated :
    effect_at (enter_context model 2) (Installed false) (Returned (5,2)) Replaced.
  Proof.
    eapply (enter_success_at model 2 3 5 _ (Installed false)).
    - exact (bind_both (Installed false)).
    - exact (entry_call (Installed false)).
  Qed.

  Lemma not_activated :
    effect_at (enter_context model 2) (Installed true) (Raised 11) Replaced.
  Proof.
    eapply (enter_error_at model 2 3 5 _ (Installed true) 11 Replaced).
    - exact (bind_both (Installed true)).
    - exact (entry_call (Installed true)).
    - done.
  Qed.
End Effects.
