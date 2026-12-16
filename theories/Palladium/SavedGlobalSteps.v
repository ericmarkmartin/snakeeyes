From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeStack CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionFrame FrameControl StackWP StackProgram
  ForcedSteps ForcedStack ForcedFrame SavedGlobalModel SavedGlobalProgram.

Local Notation trace := (forced (stack_sequence binding_program)).
Local Notation locals := (body_inputs outer_args).
Local Notation Obj := ObjectValue.
Local Notation saved := (frame_save nat + unit)%type.

(* From top down the first suspended stack holds x and the original
   target. After switch returns it also holds the second argument.
   The saved addresses include the exact code still to execute. *)
Definition after_switch callee :=
  FrameSave target_table locals [Obj 2;Obj callee]
    [LoadNameLiteral 0; ResolveGlobal; ReadLocal 2; InvokeObject 1; ReadLocal 1; InvokeObject 4].
Definition after_echo callee :=
  FrameSave target_table locals [Obj 2;Obj 2;Obj callee] [ReadLocal 1; InvokeObject 4].
Definition after_picker := FrameSave target_table locals [] [].
Definition suspended (k : frame_save nat) : saved := inl k.

Lemma captured_temporaries callee :
  stack_roots (saved_stack (after_switch callee)) = [2;callee] ∧
  stack_roots (saved_stack (after_echo callee)) = [2;2;callee].
Proof. by split. Qed.

Local Ltac push_object w x :=
  eapply force_python;
    [eapply unique_instruction with (out := Returned (ObjectValue x)) (after := w); done|].

Lemma outer_suspends ks w :
  trace 7 (Dispatching 10 outer_args ks) (w,None)
    (Dispatching 3 [2] (suspended (after_switch (selected_target w)) :: ks)) (w,None).
Proof.
  apply force_dispatch. push_object w 12.
  eapply force_python.
  { eapply unique_instruction; first done.
    exact (lift_value_at ObjectValue _ _ _ _ (target_at w)). }
  push_object w 2. push_object w 3. push_object w 2.
  eapply force_python.
  { apply (unique_request binding_api target_table locals 3 [2] [Obj 2;Obj (selected_target w)]
      (saved_code (after_switch (selected_target w))) w). }
  constructor.
Qed.

Definition switch_cost w :=
  4 + match switch_answer w with Raised _ => 1 | Returned _ => 2 end.

Lemma switch_returns ks w :
  trace (switch_cost w) (Dispatching 3 [2] ks) (w,None)
    (Returning (switch_answer w) ks) (EchoInstalled,pending (switch_answer w)).
Proof.
  unfold switch_cost. apply force_dispatch. push_object w 2. push_object w 13.
  eapply force_python.
  { eapply unique_instruction; first done.
    exact (lift_value_at ObjectValue _ _ _ _ (trigger_at w)). }
  destruct (switch_answer w) as [x|e].
  - eapply force_python; first apply unique_result.
    eapply force_python; first apply (unique_response _ _ _ (Returned x) EchoInstalled).
    constructor.
  - eapply force_python; first apply (unique_response _ _ _ (Raised e) EchoInstalled).
    constructor.
Qed.

(* The same rule applies to an exception from either nested call. *)
Lemma outer_error ks k :
  trace 2 (Returning (Raised 7) (suspended k :: ks)) (EchoInstalled,Some 7)
    (Returning (Raised 7) ks) (EchoInstalled,Some 7).
Proof.
  apply (force_resume binding_program _ _ EchoInstalled (Raised 7)).
  eapply force_python; first apply (unique_response _ _ _ (Raised 7) EchoInstalled).
  constructor.
Qed.

Lemma outer_resolves_again ks callee :
  trace 5 (Returning (Returned 2) (suspended (after_switch callee) :: ks)) (EchoInstalled,None)
    (Dispatching 8 [12] (suspended (after_echo callee) :: ks)) (EchoInstalled,None).
Proof.
  apply (force_resume binding_program _ _ EchoInstalled (Returned 2)).
  push_object EchoInstalled 12.
  eapply force_python.
  { eapply unique_instruction; first done.
    exact (lift_value_at ObjectValue _ _ _ _ (target_at EchoInstalled)). }
  push_object EchoInstalled 12.
  eapply force_python.
  { apply (unique_request binding_api target_table locals 8 [12] [Obj 2;Obj 2;Obj callee]
      (saved_code (after_echo callee)) EchoInstalled). }
  constructor.
Qed.

Lemma outer_echo ks :
  trace 2 (Dispatching 8 [12] ks) (EchoInstalled,None)
    (Returning (Returned 12) ks) (EchoInstalled,None).
Proof.
  apply force_dispatch.
  eapply force_native with (act := Respond (Returned 12)) (after := EchoInstalled).
  - intros act w. split; first by inversion 1. intros [-> ->]. constructor.
  - constructor.
Qed.

Definition picker_args := [2;2;12;2].

Lemma outer_applies_saved ks callee :
  trace 3 (Returning (Returned 12) (suspended (after_echo callee) :: ks)) (EchoInstalled,None)
    (Dispatching callee picker_args (suspended after_picker :: ks)) (EchoInstalled,None).
Proof.
  apply (force_resume binding_program _ _ EchoInstalled (Returned 12)).
  push_object EchoInstalled 2.
  eapply force_python.
  { apply (unique_request binding_api target_table locals callee picker_args [] [] EchoInstalled). }
  constructor.
Qed.

Lemma picker_returns ks :
  trace 4 (Dispatching 5 picker_args ks) (EchoInstalled,None)
    (Returning (Returned 12) ks) (EchoInstalled,None).
Proof.
  apply force_dispatch. push_object EchoInstalled 12.
  eapply force_python; first apply unique_result.
  eapply force_python; first apply (unique_response _ _ _ (Returned 12) EchoInstalled).
  constructor.
Qed.

Lemma outer_returns ks :
  trace 3 (Returning (Returned 12) (suspended after_picker :: ks)) (EchoInstalled,None)
    (Returning (Returned 12) ks) (EchoInstalled,None).
Proof.
  apply (force_resume binding_program _ _ EchoInstalled (Returned 12)).
  eapply force_python; first apply unique_result.
  eapply force_python; first apply (unique_response _ _ _ (Returned 12) EchoInstalled).
  constructor.
Qed.

(* On a later activation the first lookup already resolves to Echo.
   It cannot accept the picker's four arguments. *)
Lemma echo_arity_error ks :
  trace 2 (Dispatching 8 picker_args ks) (EchoInstalled,None)
    (Returning (Raised 7) ks) (EchoInstalled,Some 7).
Proof.
  apply force_dispatch.
  eapply force_native with (act := Respond (Raised 7)) (after := EchoInstalled).
  - intros act w. split.
    + inversion 1; subst. unfold reject_call in *. naive_solver.
    + intros [-> ->]. constructor. done.
  - constructor.
Qed.
