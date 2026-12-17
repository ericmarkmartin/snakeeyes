From Stdlib Require Import String.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace BuiltinGetattr.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionFrame ExpressionExact ExpressionTyping ExpressionBoundary
  FrameExact CallAgreement GetattrGuard GetattrModel GetattrTyping GetattrSafety GetattrDefault
  SavedGlobalModel SavedGlobalProgram SavedGlobalSupport.

Local Open Scope string_scope.
Import AttrSite AttrDefault.

Module AttrSuppressed.
  (* def alias(x, key):
         return target(x, key, x)
     The descriptor rebinds target and raises AttributeError. The
     pending exception is cleared and x gains a separate result root. *)
  Definition x := Expr.Local "x".
  Definition request := Expr.Call (Expr.Global 0) [x; Expr.Local "key"; x].
  Definition body := Body 9 ["x";"key"] target_table (Expr.Return request).
  Definition args := [2;13].
  Definition code := [LoadNameLiteral 0; ResolveGlobal; ReadLocal 0; ReadLocal 1;
                      ReadLocal 0; InvokeObject 3].
  Example lowered : lower_frame body args = Some code.
  Proof. reflexivity. Qed.

  Theorem executed :
    effect_at (frame_execution body (fast true) args) PickAndRaise (Returned 2) EchoInstalled.
  Proof.
    apply exact_frame; first by exists code.
    eapply exact_call with (f := 5) (mid := PickAndRaise) (xs := [2;13;2])
      (ready := PickAndRaise).
    - eapply exact_global with (name := 12) (key := target_key) (out := Returned 5); first done.
      exact (target_at PickAndRaise).
    - repeat (eapply exact_cons; first by apply exact_local). apply exact_no_args.
    - exact (descriptor_absent 2).
  Qed.

  Theorem safe : attr_safe (fast true) (body_inputs args) code PickAndRaise (Returned 2).
  Proof.
    apply attr_graph_safe.
    - constructor; first by exists (global_plain []).
      constructor; first by exists global_receiver.
      constructor; first by exists (global_plain []). done.
    - intros γ. apply (call_typed_iff (api true) (Getattr.dispatch binding_strings known (api true))
        (agrees true)).
      apply type_target.
      eapply type_local with (v := ObjectValue 2); first done.
      eapply type_local with (v := ObjectValue 13); first done.
      eapply type_local with (v := ObjectValue 2); first done.
      eapply type_rebound; first exact (lift_value_at ObjectValue _ _ _ _ (descriptor_absent 2)).
      + constructor; [by exists global_receiver|done].
      + by constructor.
  Qed.
End AttrSuppressed.
