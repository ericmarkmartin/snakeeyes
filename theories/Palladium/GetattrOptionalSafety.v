From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionTyping ExpressionBoundary CallAgreement GetattrGuard
  GetattrModel GetattrTyping GetattrSafety GetattrDefault GetattrFallback
  GetattrFallbackSafety GetattrSuppressed GetattrOptional SavedGlobalModel SavedGlobalProgram
  SavedGlobalSupport.

Import AttrSite AttrDefault AttrFallback.

Module OptionalSite.
  Local Notation checked valid :=
    (OptionalAttr.specialize binding_strings known (api valid) model).
  Local Notation direct valid :=
    (OptionalAttr.dispatch binding_strings known (api valid) model).
  Local Notation agreement valid :=
    (OptionalAttr.same_pair_guard _ _ _ _ _ (identifies valid)).

  (* The caller holds target 5 even when evaluating make_default()
     rebinds the same global to 8. The receiver, key and default
     retain separate root occurrences throughout the call. *)
  Theorem default_typed `{!objectsG Σ nat} γ valid field abort :
    expression_typed (checked valid) target_table (body_inputs (args field)) γ binding_heap
      (private_roots (global_extra γ)) (attr_result (result valid field abort)) []
      code (original_binding abort).
  Proof.
    apply (call_typed_iff (fast valid) (direct valid) (agreement valid)).
    apply attr_default_typed.
  Qed.

  Theorem default_safe valid field abort :
    attr_safe (checked valid) (body_inputs (args field)) code (original_binding abort)
      (result valid field abort).
  Proof.
    apply (call_safe_iff (fast valid) (direct valid) (agreement valid)).
    apply getattr_default_safe.
  Qed.

  Theorem default_executed valid field abort :
    effect_at (frame_execution body (checked valid) (args field)) (original_binding abort)
      (result valid field abort) EchoInstalled.
  Proof.
    intros r t. rewrite -(executed valid field abort r t).
    apply (call_frame_iff (fast valid) (direct valid) (agreement valid)).
  Qed.

  (* A failing make_default() leaves no argument to specialize.
     The same error raised by the descriptor in the optional lookup
     is handled after the rebinding, with a new result root for x. *)
  Example default_escapes :
    effect_at (frame_execution body (checked false) (args PresentField)) PickAndRaise
      (Raised 7) EchoInstalled.
  Proof. exact (default_executed false PresentField true). Qed.

  Example receiver_returned :
    attr_safe (checked true) (body_inputs AttrSuppressed.args) AttrSuppressed.code
      PickAndRaise (Returned 2) ∧
    effect_at (frame_execution AttrSuppressed.body (checked true) AttrSuppressed.args)
      PickAndRaise (Returned 2) EchoInstalled.
  Proof.
    split.
    - apply (call_safe_iff (fast true) (direct true) (agreement true)). apply AttrSuppressed.safe.
    - intros r t. rewrite -(AttrSuppressed.executed r t).
      apply (call_frame_iff (fast true) (direct true) (agreement true)).
  Qed.

  Example only_saved_call d :
    call_object (checked false) 5 [2;12;d] EchoInstalled =
      OptionalAttr.filtered (api false) model 2 12 d EchoInstalled ∧
    call_object (checked false) 8 [2;12;d] EchoInstalled =
      call_object (api false) 8 [2;12;d] EchoInstalled ∧
    call_object (checked false) 5 [2;2;d] EchoInstalled =
      call_object (api false) 5 [2;2;d] EchoInstalled.
  Proof. done. Qed.
End OptionalSite.
