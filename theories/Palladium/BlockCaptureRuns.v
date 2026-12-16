From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionExact ExpressionFrame
  StackProgram Block BlockControl BlockExact BlockCapture
  SavedGlobalModel SavedGlobalProgram SavedGlobalSteps SavedGlobalRuns.

Local Open Scope string_scope.

Definition capture_answer (refresh : bool) w := if refresh then Raised 7 else outer_answer w.
Definition used_target (refresh : bool) w := if refresh then 8 else selected_target w.

Section Runs.
  Variable refresh : bool.
  Local Notation bodies := (capture_blocks refresh).
  Local Notation python := (block_participant binding_api bodies).
  Local Notation m := (capture_calls refresh).
  Local Notation actual := (capture_api refresh).
  Local Notation native := (callbacks (reject_call 7)).
  Local Notation args := (body_locals (global_bodies Outer) outer_args).
  Local Notation saved w := (("saved",ObjectValue (selected_target w)) :: args).
  Local Notation locals w := (("value",ObjectValue 2) :: saved w).

  Lemma capture_switch w :
    effect_at (call m 3 [2]) w (switch_answer w) EchoInstalled.
  Proof.
    eapply (exact_block global_dispatch binding_api bodies native Switch).
    - done.
    - by eexists; reflexivity.
    - apply bind_return. eapply exact_get with (x:=2) (name:=13).
      + by apply exact_local.
      + by eapply exact_literal.
      + apply trigger_at.
  Qed.

  Lemma capture_picker :
    effect_at (call m 5 picker_args) EchoInstalled (Returned 12) EchoInstalled.
  Proof.
    eapply (exact_block global_dispatch binding_api bodies native Pick).
    - done.
    - by eexists; reflexivity.
    - apply bind_return. by apply exact_local.
  Qed.

  Lemma capture_echo :
    effect_at (call m 8 [12]) EchoInstalled (Returned 12) EchoInstalled.
  Proof.
    intros r t. exact (native_echo_run global_dispatch python (reject_call 7)
      8 12 EchoInstalled r t).
  Qed.

  Lemma capture_reject :
    effect_at (call m 8 picker_args) EchoInstalled (Raised 7) EchoInstalled.
  Proof.
    intros r t. exact (native_external_run global_dispatch python (reject_call 7)
      8 picker_args EchoInstalled r t).
  Qed.

  Lemma capture_arguments w :
    arguments_at actual target_table (locals w)
      [use_value;use_value;target_call;use_value] EchoInstalled (Returned picker_args) EchoInstalled.
  Proof.
    eapply exact_cons; first by apply exact_local.
    eapply exact_cons; first by apply exact_local.
    eapply exact_cons.
    - eapply exact_call with (f:=8) (xs:=[12]) (out:=Returned 12).
      + eapply exact_global with (name:=12) (out:=Returned 8); first done.
        exact (target_at EchoInstalled).
      + eapply exact_cons; [by apply exact_local|apply exact_no_args].
      + exact capture_echo.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
  Qed.

  Lemma capture_application w :
    switch_answer w = Returned 2 ->
    expression_at actual target_table (locals w) (captured_return refresh) EchoInstalled
      (tagged_exit ObjectValue (capture_answer refresh w)) EchoInstalled.
  Proof.
    intros Hswitch. eapply exact_call with (f:=used_target refresh w) (mid:=EchoInstalled)
      (xs:=picker_args) (ready:=EchoInstalled).
    - destruct refresh.
      + eapply exact_global with (name:=12) (out:=Returned 8); first done.
        exact (target_at EchoInstalled).
      + apply exact_local. done.
    - exact (capture_arguments w).
    - have Hwhich :
        (used_target refresh w = 5 ∧ capture_answer refresh w = Returned 12) ∨
        (used_target refresh w = 8 ∧ capture_answer refresh w = Raised 7).
      { destruct refresh,w; try discriminate; first [by left|by right]. }
      destruct Hwhich as [[-> ->]|[-> ->]]; [exact capture_picker|exact capture_reject].
  Qed.

  Lemma capture_binding w :
    expression_at actual target_table (saved w) switch_call w
      (tagged_exit ObjectValue (switch_answer w)) EchoInstalled.
  Proof.
    eapply exact_call with (f:=3) (xs:=[2]).
    - by apply exact_local.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - exact (capture_switch w).
  Qed.

  Theorem capture_effect w :
    effect_at (call m 10 outer_args) w (capture_answer refresh w) EchoInstalled.
  Proof.
    eapply (exact_block global_dispatch binding_api bodies native Outer).
    - done.
    - exists (capture_code refresh). by destruct refresh.
    - eapply bind_exact with (v:=ObjectValue (selected_target w)) (mid:=w).
      + eapply exact_global with (name:=12) (out:=Returned (selected_target w)); first done.
        exact (target_at w).
      + have Hswitch := capture_binding w. destruct w.
        * eapply bind_exact with (v:=ObjectValue 2) (mid:=EchoInstalled); first exact Hswitch.
          apply bind_return. exact (capture_application PickInstalled eq_refl).
        * destruct refresh; eapply bind_error; exact Hswitch.
        * eapply bind_exact with (v:=ObjectValue 2) (mid:=EchoInstalled); first exact Hswitch.
          apply bind_return. exact (capture_application EchoInstalled eq_refl).
  Qed.
End Runs.

Theorem capture_equivalent w r t :
  call (capture_calls false) 10 outer_args w r t <->
  call binding_calls 10 outer_args w r t.
Proof. by rewrite (capture_effect false w) (outer_effect w). Qed.

Example rereading_changes_result :
  call (capture_calls false) 10 outer_args PickInstalled (Returned 12) EchoInstalled ∧
  call (capture_calls true) 10 outer_args PickInstalled (Raised 7) EchoInstalled.
Proof. split; by apply capture_effect. Qed.
