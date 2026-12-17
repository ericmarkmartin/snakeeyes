From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionTyping ExpressionBoundary CallAgreement GetattrGuard
  GetattrModel GetattrTyping GetattrSafety GetattrDefault GetattrFallback
  SavedGlobalModel SavedGlobalProgram SavedGlobalSupport.

Import AttrSite AttrDefault AttrFallback.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.

  Lemma attr_default_typed valid field abort :
    expression_typed (fast valid) target_table (body_inputs (args field)) γ binding_heap
      (private_roots (global_extra γ)) (attr_result (result valid field abort)) []
      code (original_binding abort).
  Proof.
    apply (call_typed_iff (api valid) (Getattr.dispatch binding_strings known (api valid))
      (agrees valid)).
    apply type_target. eapply type_local with (v := ObjectValue 2); first done.
    eapply type_local with (v := ObjectValue (key field)); first done.
    apply type_obtain; first done.
    destruct abort; first done.
    eapply type_rebound; first exact (lift_value_at ObjectValue _ _ _ _ (lookup_at field (name valid))).
    - destruct field,valid; constructor; try done;
        first [by exists global_receiver|by exists (global_plain [])].
    - destruct field; try done; by constructor.
  Qed.
End Typing.

Theorem getattr_default_safe valid field abort :
  attr_safe (fast valid) (body_inputs (args field)) code (original_binding abort)
    (result valid field abort).
Proof.
  apply attr_graph_safe; last by intros; apply attr_default_typed.
  constructor; first by exists (global_plain []).
  constructor; first by exists global_receiver.
  constructor; first by exists (global_plain [4;11]).
  constructor; last done. destruct field; [by exists (global_plain [])|
    by exists (global_plain [])|by exists global_receiver].
Qed.

(* When the name is absent, the default is another occurrence of x.
   When evaluating that default itself raises AttributeError, the
   same expression propagates it and leaves the rebinding in place. *)
Example fallback_alias_or_error :
  effect_at (frame_execution body (fast false) (args AbsentField))
    PickInstalled (Returned 2) EchoInstalled ∧
  effect_at (frame_execution body (fast false) (args AbsentField))
    PickAndRaise (Raised 7) EchoInstalled.
Proof.
  split; [exact (executed false AbsentField false)|exact (executed false AbsentField true)].
Qed.
