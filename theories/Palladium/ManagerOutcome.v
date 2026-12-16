From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack ContextManager
  ExceptionStack NativeStackRuns.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import FrameControl StackProgram ManagerStack ManagerTrace
  GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps ManagerMethodEffects.

Definition first_outcome c : api_result (completion nat) nat :=
  match c with
  | BodyReturns => Returned (Completed 2)
  | ExitRejects => Raised 13
  | ExitSuppresses => Returned Suppressed
  | ExitPropagates => Raised 13
  | ExitReplaces => Raised 17
  | TruthRejects => Raised 16
  end.

(* On reuse, the replacement is already installed at lookup time.
   Calling it fails. A body failure activates the inner scope first. *)
Definition later_outcome c : api_result (completion nat) nat :=
  if body_ok c then Raised 13 else Raised 17.
Definition manager_outcome c w :=
  match w with
  | Installed true => Raised 11
  | Installed false => first_outcome c
  | Replaced => later_outcome c
  end.

Section Outcomes.
  Variable c : manager_case.
  Local Notation p := (manager_program_at c).
  Local Notation model := (stack_context p outer_scope (manager_config c)).
  Local Notation body := (stack_block p outer_scope 7).
  Local Notation program := (with_context model body 2).
  Local Notation reason := (block_response c).

  Lemma replacement_call t xs w :
    effect_at (call (manager_calls_at c t) 14 xs) w (Raised (scoped_error t)) w.
  Proof.
    intros out u.
    have Hselect : resolve (manager_calls_at c t) 14 xs w = OtherEntry by done.
    rewrite (call_selected _ _ _ _ _ Hselect).
    apply (native_external_run (manager_dispatch c) (frame_participant manager_api manager_bodies)
      (reject_call (scoped_error t))).
  Qed.

  Lemma changed_exit_call (r : api_result nat nat) w :
    effect_at (invoke_exit model 14 (exit_args model w r)) w
      (Raised (scoped_error (exit_stack outer_scope r))) w.
  Proof.
    destruct r as [a|e].
    - exact (replacement_call outer_scope [12;12;12] w).
    - exact (replacement_call (push_frame (Some e) outer_scope) [18;e;19] w).
  Qed.

  Lemma first_manager : effect_at program (Installed false) (first_outcome c) Replaced.
  Proof.
    intros out u.
    rewrite (block_at model 2 body _ _ _ _ reason _ (activated c) (block_call c Replaced)).
    rewrite (leaving_at model _ 5 _ _ _ (saved_exit_call c reason Replaced)).
    destruct c; cbn [finish_exit finish_handling drop_temporary test_exit_result stack_context
      manager_config exit_verdict exit_test first_outcome manager_reply block_response
      native_response body_ok exit_ok resolve_exception]; naive_solver.
  Qed.

  Lemma later_manager : effect_at program Replaced (later_outcome c) Replaced.
  Proof.
    have Hentry : effect_at (enter_context model 2) Replaced (Returned (14,2)) Replaced.
    { exact (enter_success_at model 2 3 14 Replaced Replaced 2 Replaced
        (bind_both c Replaced) (entry_call c Replaced)). }
    intros out u.
    rewrite (block_at model 2 body _ _ _ _ reason _ Hentry (block_call c Replaced)).
    rewrite (leaving_at model _ 14 _ _ _ (changed_exit_call reason Replaced)).
    by destruct c.
  Qed.

  Theorem method_effect w : effect_at program w (manager_outcome c w) Replaced.
  Proof.
    destruct w as [[]|].
    - exact (setup_error_at model 2 body _ _ _ (not_activated c)).
    - apply first_manager.
    - apply later_manager.
  Qed.
End Outcomes.
