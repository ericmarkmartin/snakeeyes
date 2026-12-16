From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression FrameControl FrameSteps FrameStackRuns
  FrameCaller FrameThunk StackProgram NestedCalls CallbackFrames NestedFrames.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  PolicyAllocations PolicyBounds NestedExecution.

Local Open Scope nat_scope.

Section Trace.
  Variable depth : nat.
  Variable fails : bool.
  Variable enabled : PythonCallbacks.policy unit nat.

  (* n thunks below the current one. The leaf invokes either
     Echo(11) or Relay(8), whose nullary request raises. *)
  Fixpoint inner_pairs n :=
    match n with
    | 0 => charge_pair (if fails then enabled Relay 10 8 tt else enabled Echo 15 11 tt) 0
    | S i => charge_pair (enabled Relay 10 (thunk_id i) tt) (inner_pairs i)
    end.
  Definition callback_pairs := inner_pairs (S depth).
  Definition policy_log (log : list nat) :=
    if fails then log else if enabled Echo 15 11 tt then log else 11 :: log.

  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation lifted := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation dispatch := (framed_route depth enabled).
  Local Notation frames := (framed_bodies depth fails).
  Local Notation choose := (method_select (Aux:=list nat) dispatch).
  Local Notation native := (methods ptr syms log_retain fallback).
  Definition policy_methods :=
    generated_methods dispatch nested_api frames fail ptr syms log_retain.
  Local Notation m := (stack_semantics policy_methods).
  Local Notation bound f xs := (nested_bound syms (call m f xs)).
  Local Notation result := (nested_result fails).

  Lemma policy_outer w r t :
    call m 13 [10;thunk_id depth] w r t <-> call m 10 [thunk_id depth] w r t.
  Proof.
    rewrite (call_selected m 13 [10;thunk_id depth] w (PythonFrame (inl Outer)) eq_refl)
      (executed_python choose lifted frames native).
    exact (caller_body_execution (replace_calls lifted (call m)) 14 10 (thunk_id depth) w r t).
  Qed.

  Lemma policy_thunk i w r t :
    i ≤ depth ->
    (call m (thunk_id i) [] w r t <->
     call m (next_method fails i).1 [(next_method fails i).2] w r t).
  Proof.
    intros Hi.
    have Hr := PythonCallbacks.preserved (route_at depth) enabled (thunk_id i) [] (erase w)
      (Thunk i) (route_thunk depth i Hi).
    rewrite (call_selected m (thunk_id i) [] w _ Hr)
      (executed_python choose lifted frames native).
    exact (thunk_execution (replace_calls lifted (call m)) (thunk_code_id depth i)
      (next_method fails i).1 (next_method fails i).2 w r t).
  Qed.

  Lemma policy_inside i log :
    i ≤ depth ->
    bound (thunk_id i) [] (tt,log) (inner_pairs i) result (tt,policy_log log).
  Proof.
    induction i as [|i IH]; intros Hi.
    - apply (nested_redirect syms _ (call m (next_method fails 0).1 [(next_method fails 0).2])
        _ (tt,log)); first by intros σ r u; apply policy_thunk.
      unfold policy_log. cbn [inner_pairs]. destruct fails.
      + apply (policy_relay (route_at depth) nested_api bodies 7 callback_code_id
          enabled ptr syms log_retain 10 8 tt log 0); first done.
        by apply (policy_unregistered (route_at depth) nested_api bodies 7 callback_code_id
          enabled ptr syms log_retain).
      + change (bound 15 [11] (tt,log) (charge_pair (enabled Echo 15 11 tt) 0)
          (Returned 11) (tt,if enabled Echo 15 11 tt then log else 11::log)).
        pose proof (policy_echo (route_at depth) nested_api bodies 7 callback_code_id
          enabled ptr syms log_retain 15 11 tt log eq_refl) as H.
        by destruct (enabled Echo 15 11 tt).
    - apply (nested_redirect syms _ (call m 10 [thunk_id i]) _ (tt,log)).
      + intros σ r u. exact (policy_thunk (S i) _ _ _ Hi).
      + apply (policy_relay (route_at depth) nested_api bodies 7 callback_code_id
          enabled ptr syms log_retain 10 (thunk_id i) tt log (inner_pairs i)); first done.
        apply IH. lia.
  Qed.

  Theorem policy_trace log :
    bound 13 [10;thunk_id depth] (tt,log) callback_pairs result (tt,policy_log log).
  Proof.
    apply (nested_redirect syms _ (call m 10 [thunk_id depth]) _ (tt,log)).
    - intros σ r t. apply policy_outer.
    - apply (policy_relay (route_at depth) nested_api bodies 7 callback_code_id
        enabled ptr syms log_retain 10 (thunk_id depth) tt log (inner_pairs depth)); first done.
      by apply policy_inside.
  Qed.
End Trace.
