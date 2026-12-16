From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP ForcedSteps ForcedStack ForcedFrame SuspendedRoots
  SavedGlobalModel SavedGlobalProgram SavedGlobalSteps BoundGraph BoundDescriptor BoundProgram
  BoundResults.

Local Notation trace := (forced (stack_sequence method_program)).
Local Notation locals := (body_inputs method_args).
Local Notation Obj := ObjectValue.

(* One temporary remains after passing switch its argument. Its
   identity is the new wrapper, distinct from both method functions. *)
Definition suspended_method history :=
  FrameSave target_table locals [Obj (fresh_wrapper history)] [InvokeObject 1].
Definition suspended_result := FrameSave target_table locals [] [].

Lemma method_roots history :
  suspended_roots (suspended_method history) = [fresh_wrapper history;12;3;2].
Proof. reflexivity. Qed.

Local Ltac push_object w x :=
  eapply force_python;
    [eapply unique_instruction with (out := Returned (ObjectValue x)) (after := w); done|].

Lemma method_suspends ks w :
  trace 7 (Dispatching 10 method_args ks) (w,None)
    (Dispatching 3 [2] (suspended (suspended_method w.2)::ks)) (allocate_wrapper w,None).
Proof.
  apply force_dispatch. push_object w 2. push_object w 12.
  eapply force_python.
  { eapply unique_instruction; first done.
    exact (lift_value_at ObjectValue _ _ _ _ (bind_target_at w)). }
  push_object (allocate_wrapper w) 3. push_object (allocate_wrapper w) 2.
  eapply force_python.
  { apply (unique_request method_api target_table locals 3 [2]
      [Obj (fresh_wrapper w.2)] [InvokeObject 1] (allocate_wrapper w)). }
  constructor.
Qed.

Lemma method_switch_returns ks w :
  trace (switch_cost w.1) (Dispatching 3 [2] ks) (w,None)
    (Returning (switch_answer w.1) ks) (change_method w,pending (switch_answer w.1)).
Proof.
  unfold switch_cost. apply force_dispatch. push_object w 2. push_object w 13.
  eapply force_python.
  { eapply unique_instruction; first done.
    exact (lift_value_at ObjectValue _ _ _ _ (replace_target_at w)). }
  destruct (switch_answer w.1) as [x|e].
  - eapply force_python; first apply unique_result.
    eapply force_python; first apply (unique_response _ _ _ (Returned x) (change_method w)).
    constructor.
  - eapply force_python; first apply (unique_response _ _ _ (Raised e) (change_method w)).
    constructor.
Qed.

Theorem method_suspended_after_edit ks w :
  trace (7 + switch_cost w.1) (Dispatching 10 method_args ks) (w,None)
    (Returning (switch_answer w.1) (suspended (suspended_method w.2)::ks))
    (method_after w,pending (switch_answer w.1)).
Proof.
  eapply forced_append; first apply method_suspends.
  exact (method_switch_returns _ (allocate_wrapper w)).
Qed.

Lemma method_resumes ks phase history :
  let w := (EchoInstalled,phase::history) in
  trace 2 (Returning (Returned 2) (suspended (suspended_method history)::ks)) (w,None)
    (Dispatching (fresh_wrapper history) [2] (suspended suspended_result::ks)) (w,None).
Proof.
  intros w. apply (force_resume method_program _ _ w (Returned 2)).
  eapply force_python.
  { apply (unique_request method_api target_table locals (fresh_wrapper history) [2] [] [] w). }
  constructor.
Qed.

(* If the getter aborts, the caller unwinds without invoking the
   already allocated wrapper or undoing the change to the class. *)
Theorem aborted_method ks history :
  trace 14 (Dispatching 10 method_args ks) ((PickAndRaise,history),None)
    (Returning (Raised 7) ks) ((EchoInstalled,PickAndRaise::history),Some 7).
Proof.
  eapply (forced_append _ 12 _ _ _ _ 2); first exact
    (method_suspended_after_edit ks (PickAndRaise,history)).
  apply (force_resume method_program _ _ _ (Raised 7)).
  eapply force_python; first apply (unique_response _ _ _ (Raised 7) _).
  constructor.
Qed.
