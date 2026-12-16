From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride RetainedHook
  Interop NativeExamples CallStack Participants CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionExact
  ExpressionFrame ExpressionHook ExpressionRelayHook FrameControl FrameSteps FrameStackRuns
  FrameExact StackProgram StackCallbacks DynamicName DynamicLookup.

Local Open Scope string_scope.

Section Calls.
  Variable fails : bool.
  Local Notation m := (name_semantics fails).
  Local Notation full := (name_full fails).
  Local Notation actual := (name_api fails).
  Local Notation py := (frame_participant full name_bodies).
  Local Notation out := (name_exception (λ _ : unit, 7) (fetch_result fails)).
  Local Notation after := (fetch_world fails).

  Lemma fetch_name_at :
    effect_at (call m 11 []) hook_start out after.
  Proof.
    intros r t. transitivity (frame_execution read_body actual [] hook_start r t).
    - apply (executed_python name_route full name_bodies (callbacks (reject_call 7)) ReaderFrame).
    - transitivity (frame_execution read_body full [] hook_start r t).
      + by rewrite !(frame_execution_source _ _ _ _ _ _ _ compile_read).
      + exact (read_execution _ _ _ (fetch_lookup fails) r t).
  Qed.

  Lemma relay_name_at :
    effect_at (call m 10 [11]) hook_start out after.
  Proof.
    intros r t. transitivity (call m 11 [] hook_start r t).
    - exact (native_relay_run name_route py (reject_call 7) 10 11 hook_start r t).
    - apply fetch_name_at.
  Qed.

  Lemma compute_name :
    expression_at actual (body_pool name_caller) (body_locals name_caller name_args)
      (Expr.Call (Expr.Local "relay") [Expr.Local "fetch"]) hook_start
      (tagged_exit ObjectValue out) after.
  Proof.
    eapply exact_call with (f:=10) (xs:=[11]).
    - apply exact_local. done.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - exact relay_name_at.
  Qed.

  Lemma dynamic_expression_at :
    expression_at actual (body_pool name_caller) (body_locals name_caller name_args)
      dynamic_name hook_start (tagged_exit ObjectValue (name_answer fails)) (name_final fails).
  Proof.
    have Hkey := compute_name. destruct fails.
    - eapply name_error with (x:=2); [by apply exact_local|exact Hkey].
    - eapply exact_get with (x:=2) (name:=6) (out:=Returned 2).
      + by apply exact_local.
      + exact Hkey.
      + apply (dynamic_attribute_at _ (λ _,7) 2 6 retained_success (Returned 2)).
        exact (retained_second (hook_events retained_success)).
  Qed.

  Theorem dynamic_call_at :
    effect_at (call m 13 name_args) hook_start (name_answer fails) (name_final fails).
  Proof.
    eapply (exact_python name_route full name_bodies (callbacks (reject_call 7)) CallerFrame).
    - done.
    - by exists name_code.
    - exact dynamic_expression_at.
  Qed.
End Calls.
