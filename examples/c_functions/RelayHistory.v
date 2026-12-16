From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram PrivateExample
  SavedGlobalModel SavedGlobalProgram RelayBinding RelayResult.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds.

Local Open Scope nat_scope.

Definition record_increment (x : nat) (v : binding_state * list nat) := (v.1,x :: v.2).
Definition final_log w (log : list nat) :=
  match w with
  | PickInstalled => 2 :: log
  | PickAndRaise => log
  | EchoInstalled => 3 :: log
  end.
Definition active_frames w :=
  match w with PickInstalled => 2 | PickAndRaise | EchoInstalled => 1 end.

Section Execution.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation lifted := (extended_api (Aux:=list nat) binding_api).
  Local Notation fail := (reject_call (W:=binding_state) 7).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) relay_dispatch).
  Local Notation python := (frame_participant lifted relay_bodies).
  Local Notation native := (methods ptr syms record_increment fallback).
  Definition relay_methods := generated_methods relay_dispatch binding_api relay_bodies
    fail ptr syms record_increment.
  Local Notation m := (stack_semantics relay_methods).

  (* The descriptor changes the public world *inside* a pending C
     invocation. Echo needs one more C frame only after a normal exit. *)
  Lemma thunk_history w log :
    call_bound syms (call m 3 []) (w,log)
      (match w with PickAndRaise => 0 | _ => 1 end)
      (switch_answer w) (EchoInstalled,match w with PickAndRaise => log | _ => 2 :: log end).
  Proof.
    have Hstep := λ σ, triggered_relay choose lifted native ((w,log),σ)
      (switch_answer w) ((EchoInstalled,log),σ) eq_refl
      (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (trigger_at w))).
    destruct w.
    - apply (bound_redirect _ _ (call m 8 [2]) _ (EchoInstalled,log)); first done.
      by apply (bound_echo choose python ptr syms record_increment fallback).
    - by apply bound_local.
    - apply (bound_redirect _ _ (call m 8 [2]) _ (EchoInstalled,log)); first done.
      by apply (bound_echo choose python ptr syms record_increment fallback).
  Qed.

  Theorem relay_history w log :
    call_bound syms (call m 10 [3]) (w,log) (active_frames w)
      (relay_answer w) (EchoInstalled,final_log w log).
  Proof.
    apply (bound_redirect _ _ (call m (selected_target w) [3]) _ (w,log)).
    - intros σ. exact (resolved_relay choose lifted native 3 ((w,log),σ)
        (selected_target w) ((w,log),σ) eq_refl
        (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (target_at w)))).
    - destruct w.
      + apply (bound_relay choose python ptr syms record_increment fallback); first done.
        exact (thunk_history PickInstalled log).
      + apply (bound_relay choose python ptr syms record_increment fallback); first done.
        exact (thunk_history PickAndRaise log).
      + by apply (bound_echo choose python ptr syms record_increment fallback).
  Qed.
End Execution.
