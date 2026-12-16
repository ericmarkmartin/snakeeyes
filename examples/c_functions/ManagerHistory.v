From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager ExceptionStack
  Interop CallExecution.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import ManagerTrace ManagerSimple ManagerStack ManagerProjection
  GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps ManagerMethodEffects ManagerOutcome.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection ServiceCallbacks
  ManagerCallbacks ManagerClient ManagerBounds ManagerRetains ManagerReduction.

Local Open Scope nat_scope.

(* A saved Python exit can still call C even after its slot has been
   replaced. On later activations the replacement itself is captured. *)
Definition saved_enabled c w :=
  match w with Installed _ => exit_ok c | Replaced => false end.
Definition exit_arg (reason : api_result nat nat) :=
  match reason with Returned _ => 12 | Raised e => e end.
Definition saved_response c w reason :=
  native_response (saved_enabled c w) (exit_stack outer_scope reason) (exit_arg reason).
Definition block_log c log := saved_log (body_ok c) 2 log.
Definition active_log c w log :=
  saved_log (saved_enabled c w) (exit_arg (block_response c)) (block_log c log).
Definition manager_log c w log :=
  match w with Installed true => log | _ => active_log c w log end.
Definition active_slots c w := Nat.max (slot_count (body_ok c)) (slot_count (saved_enabled c w)).
Definition manager_slots c w :=
  match w with Installed true => 0 | _ => active_slots c w end.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation model := (stack_context p outer_scope (compiled_config c)).
  Local Notation body := (stack_block p outer_scope 7).
  Local Notation program := (with_context model body 2).
  Local Notation invoke t := (call (stack_semantics (p t))).

  Lemma reply_history w t cls obj tb log :
    history syms (invoke t (bound_exit w) [cls;obj;tb]) (Replaced,log)
      (slot_count (saved_enabled c w)) (native_response (saved_enabled c w) t obj)
      (Replaced,saved_log (saved_enabled c w) obj log).
  Proof.
    destruct w as [b|].
    - apply (history_redirect _ _ (invoke t 8 [obj]) _ (Replaced,log)).
      + intros σ r u. apply saved_redirect.
      + apply (unary_history ptr syms c t 8 _ _ _ (exit_ok c)). by destruct c.
    - apply history_local. intros σ. by apply unusable.
  Qed.

  Lemma leave_history w (reason : api_result nat nat) log :
    history syms (leave_context model (bound_exit w) reason) (Replaced,log)
      (slot_count (saved_enabled c w)) (cleanup_answer c reason (saved_response c w reason))
      (Replaced,saved_log (saved_enabled c w) (exit_arg reason) log).
  Proof.
    pose (run := λ v, invoke_exit model (bound_exit w) (exit_args model v reason) v).
    pose (finish := λ reply, finish_exit model (bound_exit w) reason reply).
    have Hreply : history syms run (Replaced,log) (slot_count (saved_enabled c w))
      (saved_response c w reason) (Replaced,saved_log (saved_enabled c w) (exit_arg reason) log).
    { destruct reason as [a|e].
      - exact (reply_history w outer_scope 12 12 12 log).
      - exact (reply_history w (push_frame (Some e) outer_scope) 18 e 19 log). }
    rewrite -(Nat.max_0_r (slot_count _)).
    apply (history_compose syms run finish _ _ _ _ _ _ _ Hreply).
    apply history_local. intros σ. apply manager_cleanup.
  Qed.

  Lemma activated_history w log :
    entry_reply w = Returned 2 ->
    history syms program (w,log) (active_slots c w) (manager_outcome c w)
      (Replaced,active_log c w log).
  Proof.
    intros Hok.
    apply (history_redirect syms _ (then_history (body 2) (leave_context model (bound_exit w)))
      _ (Replaced,log)).
    - intros σ. by apply manager_opened.
    - have Heq : manager_outcome c w =
          cleanup_answer c (block_response c) (saved_response c w (block_response c)).
      { destruct w as [[]|]; first done; by destruct c. }
      rewrite Heq.
      apply (history_compose _ _ _ _ _ (block_response c) (Replaced,block_log c log)).
      + apply (unary_history ptr syms c outer_scope 7 _ _ _ (body_ok c)). by destruct c.
      + apply leave_history.
  Qed.

  Theorem manager_history w log :
    history syms program (w,log) (manager_slots c w) (manager_outcome c w)
      (Replaced,manager_log c w log).
  Proof.
    destruct w as [[]|].
    - apply history_local. intros σ. apply manager_setup_fails.
    - by apply (activated_history (Installed false)).
    - by apply (activated_history Replaced).
  Qed.
End History.

Lemma one_slot c w : manager_slots c w ≤ 1.
Proof. destruct w as [[]|], c; vm_compute; lia. Qed.

Example echo_after_body log :
  manager_log BodyReturns (Installed false) log = 12 :: 2 :: log ∧
  manager_slots BodyReturns (Installed false) = 1.
Proof. done. Qed.

Example echo_after_exception log :
  manager_log TruthRejects (Installed false) log = 13 :: log ∧
  manager_outcome TruthRejects (Installed false) = Raised 16.
Proof. done. Qed.
