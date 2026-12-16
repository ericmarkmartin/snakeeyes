From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack Interop NativeExamples
  NativeStack CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP StackProgram ForcedSteps ForcedStack ForcedFrame
  ForcedReturn ForcedCalls GetterHeap ManagerHeap ManagerMethod.

Local Notation append := (forced_append _ _ _ _ _ _ _ _ _).
Local Ltac read_object w x :=
  eapply force_python;
    [eapply unique_instruction with (out := Returned (ObjectValue x)) (after := w); done|].

Definition native_response (enabled : bool) t x : api_result nat nat :=
  if enabled then Returned x else Raised (scoped_error t).

Section Steps.
  Variable c : manager_case.
  Variable t : ExceptionStack.handler_stack nat.
  Local Notation p := (manager_program_at c t).
  Local Notation trace := (forced (stack_sequence p)).
  Local Notation calls := (call (manager_calls_at c t)).

  Lemma method_enter_steps ks w :
    trace (4 + response_steps (entry_reply w)) (Dispatching 3 [] ks) (w,None)
      (Returning (entry_reply w) ks) (Replaced,pending (entry_reply w)).
  Proof.
    apply force_dispatch. read_object w 2. read_object w 6.
    eapply force_return_instruction; [done|done|].
    exact (lift_value_at ObjectValue _ _ _ _ (entry_effect w)).
  Qed.

  Lemma method_native_steps f x w (enabled : bool) ks :
    manager_dispatch c f [x] w = (if enabled then NativeEntry Echo else OtherEntry) ->
    let r := native_response enabled t x in
    trace 2 (Dispatching f [x] ks) (w,None) (Returning r ks) (w,pending r).
  Proof.
    intros Hsel r. apply force_dispatch.
    change (trace 1 (Executing (begin_body p (manager_dispatch c f [x] w) f [x]) ks)
      (w,None) (Returning r ks) (w,pending r)).
    rewrite Hsel. destruct enabled.
    - eapply force_native with (act := Respond (Returned x)) (after := w).
      + intros act u. split; first by inversion 1. intros [-> ->]. constructor.
      + constructor.
    - eapply force_native with (act := Respond (Raised (scoped_error t))) (after := w).
      + intros act u. split.
        * inversion 1; subst. unfold reject_call in *. naive_solver.
        * intros [-> ->]. constructor. done.
      + constructor.
  Qed.

  Local Notation exit_table := (Pools [8] []).
  Local Notation inside cls v tb := (body_inputs [cls;v;tb]).
  Local Notation frame cls v tb := (FrameSave exit_table (inside cls v tb) [] []).

  Lemma method_exit_first cls v tb ks w :
    trace 4 (Dispatching 5 [cls;v;tb] ks) (w,None)
      (Dispatching 8 [v] (inl (frame cls v tb) :: ks)) (w,None).
  Proof.
    apply force_dispatch. read_object w 8. read_object w v.
    eapply force_python.
    { apply (unique_request manager_api exit_table (inside cls v tb) 8 [v] [] [] w). }
    constructor.
  Qed.

  Lemma method_exit_steps cls v tb ks w :
    let r := native_response (exit_ok c) t v in
    trace (6 + S (response_steps r)) (Dispatching 5 [cls;v;tb] ks) (w,None)
      (Returning r ks) (w,pending r).
  Proof.
    intros r.
    have Hsel : manager_dispatch c 8 [v] w =
        (if exit_ok c then NativeEntry Echo else OtherEntry) by destruct c.
    eapply (append (method_exit_first cls v tb ks w)).
    eapply (append (method_native_steps 8 v w _ _ Hsel)).
    apply force_tail_resume.
  Qed.
End Steps.
