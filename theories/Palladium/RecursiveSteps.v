From Stdlib Require Import ssreflect.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack
  NativeStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl StackWP StackProgram ForcedSteps ForcedStack ForcedFrame
  RecursiveModel RecursiveBody.

Local Notation trace := (forced (stack_sequence next_program)).
Local Notation inputs := [ObjectValue 2].
Definition next_save : frame_save nat + unit := inl (FrameSave next_pool inputs [] []).

(* One dispatch, four ordinary instructions, one request. The callee
   and the successor state are determined by the same descriptor read. *)
Lemma next_descend ks w :
  trace 6 (Dispatching 3 [2] ks) (w,None)
    (Dispatching (next_callable w) [2] (next_save :: ks)) (after_getter w,None).
Proof.
  apply force_dispatch.
  eapply force_python.
  { eapply unique_instruction with (out := Returned (ObjectValue 2)) (after := w); done. }
  eapply force_python.
  { eapply unique_instruction with (out := Returned (ObjectValue 6)) (after := w); done. }
  eapply force_python.
  { eapply unique_instruction with (out := Returned (ObjectValue (next_callable w)))
      (after := after_getter w); first done.
    exact (next_read (call_object next_api) w). }
  eapply force_python.
  { eapply unique_instruction with (out := Returned (ObjectValue 2)) (after := after_getter w);
      done. }
  eapply force_python.
  { apply (unique_request next_api next_pool inputs (next_callable w) [2] [] [] (after_getter w)). }
  constructor.
Qed.

(* Dispatching either Echo or an unsupported object takes two steps.
   Echo returns the receiver. Calling str 6 yields pending exception 7. *)
Lemma next_leaf ks leaf :
  trace 2 (Dispatching (leaf_value leaf) [2] ks) (Countdown 0 leaf,None)
    (Returning (leaf_result leaf) ks) (Countdown 0 leaf,pending (leaf_result leaf)).
Proof.
  apply force_dispatch. destruct leaf.
  - eapply force_native with (act := Respond (Returned 2)) (after := Countdown 0 CallEcho).
    + intros act w. split; first by inversion 1. intros [-> ->]. constructor.
    + constructor.
  - eapply force_native with (act := Respond (Raised 7)) (after := Countdown 0 BadCall).
    + intros act w. split.
      * inversion 1; subst. unfold reject_call in *. naive_solver.
      * intros [-> ->]. constructor. done.
    + constructor.
Qed.

Definition unwind_cost (out : api_result nat nat) :=
  match out with Returned _ => 3 | Raised _ => 2 end.

(* Resuming with an exception skips the expression's return step. *)
Lemma next_unwind ks w out :
  trace (unwind_cost out) (Returning out (next_save :: ks)) (w,pending out)
    (Returning out ks) (w,pending out).
Proof.
  destruct out as [x|e]; apply force_resume.
  - eapply force_python; first apply unique_result.
    eapply force_python; first apply (unique_response _ _ _ (Returned x) w).
    constructor.
  - eapply force_python; first apply (unique_response _ _ _ (Raised e) w).
    constructor.
Qed.
