From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct FrameControl FrameSteps
  FrameStackRuns StackProgram CallbackFrames SavedGlobalModel SavedGlobalProgram RoutedField.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  NormalizedCallbacks PolicyBounds PolicyAllocations CallSpace.

Local Open Scope nat_scope.
Import FieldDispatch.

(* Logging the world as well as the identity distinguishes the two
   possible orders even when exactly one native call is made. *)
Definition dispatch_log := list (binding_state * nat).
Definition log_dispatch (x : nat) (w : binding_state * dispatch_log) :=
  (w.1,(w.1,x)::w.2).

Section History.
  Variable enabled : PythonCallbacks.policy binding_state nat.
  Definition record_echo w (log : dispatch_log) :=
    if enabled Echo 8 2 w then log else (w,2)::log.
  Definition echo_cost w := charge_pair (enabled Echo 8 2 w) 0.
  Definition repeated_cost w :=
    match switch_answer w with Returned _ => echo_cost EchoInstalled | Raised _ => 0 end.
  Definition required_pairs w := Nat.max (echo_cost w) (repeated_cost w).
  Definition total_entries w := echo_cost w + repeated_cost w.
  Definition dispatch_history w log :=
    let saved := record_echo w log in
    match switch_answer w with
    | Returned _ => record_echo EchoInstalled saved
    | Raised _ => saved
    end.

  Lemma at_most_one_pair w : required_pairs w ≤ 1.
  Proof.
    apply Nat.max_lub; unfold repeated_cost, echo_cost, charge_pair; repeat case_match; lia.
  Qed.

  Variable ptr : pointers nat.
  Variable syms : symbols.
  Definition field_choice := PythonCallbacks.select select enabled.
  Definition field_bodies := PythonCallbacks.extend bodies code.
  Local Notation fail := (reject_call (W:=binding_state) 7).
  Local Notation lifted := (extended_api (Aux:=dispatch_log) binding_api).
  Local Notation fallback := (extended_fallback (Aux:=dispatch_log) fail).
  Local Notation choose := (method_select (Aux:=dispatch_log) field_choice).
  Local Notation native := (methods ptr syms log_dispatch fallback).
  Definition direct_field :=
    generated_methods field_choice binding_api field_bodies fail ptr syms log_dispatch.
  Definition compiled_field :=
    normalized_methods field_choice binding_api field_bodies 7 ptr syms log_dispatch.
  Local Notation m := (stack_semantics direct_field).
  Local Notation api := (replace_calls lifted (call m)).
  Local Notation space := (call_space syms).

  Lemma use_echo w log :
    space (call m 8 [2]) (w,log) (echo_cost w) (echo_cost w)
      (Returned 2) (w,record_echo w log).
  Proof.
    pose proof (policy_echo select binding_api bodies 7 code enabled ptr syms
      log_dispatch 8 2 w log eq_refl) as H.
    unfold echo_cost, record_echo. by destruct (enabled Echo 8 2 w).
  Qed.

  Lemma use_field w log :
    space (lookup_field api 2 13) (w,log) 0 0 (switch_answer w) (EchoInstalled,log).
  Proof.
    apply space_local. intros σ r [[u next] τ].
    change (((lookup_field binding_api 2 13 w r u ∧ next = log) ∧ τ = σ) <->
      r = switch_answer w ∧ ((u,next),τ) = ((EchoInstalled,log),σ)).
    change (lookup_field binding_api 2 13) with
      (generic_get switch_attributes 2 13).
    rewrite trigger_at. naive_solver.
  Qed.

  Lemma use_read w log :
    space (read api) (w,log) (echo_cost w) (echo_cost w)
      (switch_answer w) (EchoInstalled,record_echo w log).
  Proof.
    pose proof (space_continue syms (call m 8 [2]) (λ x, lookup_field api x 13)
      _ _ _ _ _ _ _ _ _ (use_echo w log) (use_field w (record_echo w log))) as H.
    by rewrite Nat.max_0_r Nat.add_0_r in H.
  Qed.

  Theorem field_history w log :
    space (call m 3 inputs) (w,log) (required_pairs w) (total_entries w)
      (switch_answer w) (EchoInstalled,dispatch_history w log).
  Proof.
    apply (space_redirect syms _ (action api) _ (w,log)).
    - intros σ r t.
      rewrite (call_selected m 3 inputs ((w,log),σ) (PythonFrame (inl tt)) eq_refl)
        (executed_python choose lifted field_bodies native).
      apply execution.
    - have Hread := use_read w log.
      unfold required_pairs, total_entries, repeated_cost, dispatch_history.
      destruct (switch_answer w) as [x|e] eqn:Hr.
      + have Hx : x = 2 by destruct w; inversion Hr. subst x.
        eapply space_continue; first exact Hread. apply use_echo.
      + rewrite Nat.max_0_r Nat.add_0_r. by apply space_stop.
  Qed.
End History.
