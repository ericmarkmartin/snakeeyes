From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace BuiltinGetattr.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionFrame ExpressionExact ExpressionInterop FrameExact
  GetattrGuard GetattrModel GetattrCases GetattrDefault CallAgreement
  SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.
Import AttrSite AttrDefault.

Module AttrFallback.
  (* def read(x, make_default, key):
         return target(x, key, make_default())
     The default computation always runs before lookup. Its failure
     is outside the optional getter's AttributeError filter. *)
  Definition receiver := Expr.Local "x".
  Definition key_arg := Expr.Local "key".
  Definition make := Expr.Call (Expr.Local "make_default") [].
  Definition request := Expr.Call (Expr.Global 0) [receiver;key_arg;make].
  Definition body := Body 9 ["x";"make_default";"key"] target_table (Expr.Return request).
  Definition args field := [2;3;key field].
  Definition code := [LoadNameLiteral 0; ResolveGlobal; ReadLocal 0; ReadLocal 2;
                      ReadLocal 1; InvokeObject 0; InvokeObject 3].

  Example lowered field : lower_frame body (args field) = Some code.
  Proof. reflexivity. Qed.

  Local Notation exact valid field := (expression_at (api valid) target_table
    (body_locals body (args field))).
  Local Notation obj := (tagged_exit ObjectValue).

  Lemma default_at valid field w :
    exact valid field make w (obj (obtained valid w)) EchoInstalled.
  Proof.
    eapply exact_call with (f := 3) (mid := w) (ready := w) (xs := []).
    - by apply exact_local.
    - apply exact_no_args.
    - exact (fetch_at valid w).
  Qed.

  Theorem request_at valid field abort :
    exact valid field request (original_binding abort)
      (obj (result valid field abort)) EchoInstalled.
  Proof.
    have Hresolve : exact valid field (Expr.Global 0) (original_binding abort)
        (Returned (ObjectValue 5)) (original_binding abort).
    { eapply exact_global with (name := 12) (key := target_key) (out := Returned 5); first done.
      destruct abort; apply target_at. }
    destruct abort.
    - eapply argument_error; first exact Hresolve.
      eapply later_error with (x := 2); first by apply exact_local.
      eapply later_error with (x := key field); first by apply exact_local.
      apply first_error. exact (default_at valid field PickAndRaise).
    - eapply exact_call; first exact Hresolve.
      + eapply exact_cons with (x := 2); first by apply exact_local.
        eapply exact_cons with (x := key field); first by apply exact_local.
        eapply exact_cons with (x := name valid); last apply exact_no_args.
        exact (default_at valid field PickInstalled).
      + exact (lookup_at field (name valid)).
  Qed.

  Theorem executed valid field abort :
    effect_at (frame_execution body (fast valid) (args field)) (original_binding abort)
      (result valid field abort) EchoInstalled.
  Proof.
    have Hrun : effect_at (frame_execution body (api valid) (args field)) (original_binding abort)
        (result valid field abort) EchoInstalled.
    { apply exact_frame; first by exists code. exact (request_at valid field abort). }
    intros r t. rewrite -(Hrun r t).
    exact (call_frame_iff (api valid) (Getattr.dispatch binding_strings known (api valid))
      (agrees valid) body (args field) (original_binding abort) r t).
  Qed.
End AttrFallback.
