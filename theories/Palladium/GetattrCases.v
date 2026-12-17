From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionFrame ExpressionExact ExpressionInterop FrameExact FlowPath
  GetattrGuard GetattrSource GetattrModel CallAgreement SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.
Import AttrSite.

Module AttrCaller.
  (* def read(x, fetch):
         return target(x, fetch())
     The module initially aliases target to getattr. Neither the
     spelling nor its pre-argument value grants a fast path. *)
  Definition receiver := Expr.Local "x".
  Definition obtain := Expr.Call (Expr.Local "fetch") [].
  Definition request := Expr.Call (Expr.Global 0) [receiver;obtain].
  Definition raw := Expr.GetAttr receiver obtain.
  Definition body := Body 9 ["x";"fetch"] target_table (Expr.Return request).
  Definition args := [2;3].
  Definition locals := body_locals body args.
  Definition code := [LoadNameLiteral 0; ResolveGlobal; ReadLocal 0; ReadLocal 1;
                      InvokeObject 0; InvokeObject 2].
  Example lowered : lower_frame body args = Some code.
  Proof. reflexivity. Qed.

  Local Notation exact valid := (expression_at (api valid) target_table locals).
  Local Notation obj := (tagged_exit ObjectValue).
  Lemma resolve_at valid w :
    exact valid (Expr.Global 0) w (Returned (ObjectValue (selected_target w))) w.
  Proof.
    eapply exact_global with (name := 12) (key := target_key)
      (out := Returned (selected_target w)); first done. exact (target_at w).
  Qed.

  Lemma receiver_at valid w : exact valid receiver w (Returned (ObjectValue 2)) w.
  Proof. by apply exact_local. Qed.

  Lemma obtain_at valid w :
    exact valid obtain w (obj (obtained valid w)) EchoInstalled.
  Proof.
    eapply exact_call with (f := 3) (mid := w) (ready := w) (xs := []).
    - by apply exact_local.
    - apply exact_no_args.
    - exact (fetch_at valid w).
  Qed.

  Lemma request_at valid w :
    exact valid request w (obj (reply valid w)) EchoInstalled.
  Proof.
    have Hdec : w = PickAndRaise ∨ w ≠ PickAndRaise by destruct w; naive_solver.
    destruct Hdec as [->|H].
    - eapply argument_error; first apply resolve_at.
      eapply later_error; first apply receiver_at. apply first_error.
      exact (obtain_at valid PickAndRaise).
    - eapply exact_call; first apply resolve_at; last exact (invoke_at valid w H).
      eapply exact_cons; first apply receiver_at.
      eapply exact_cons; last apply exact_no_args.
      destruct w; try done; apply (obtain_at valid).
  Qed.

  Theorem executed valid w :
    effect_at (frame_execution body (fast valid) args) w (reply valid w) EchoInstalled.
  Proof.
    have Hrun : effect_at (frame_execution body (api valid) args) w
        (reply valid w) EchoInstalled.
    { apply exact_frame; first by exists code. exact (request_at valid w). }
    intros r t. rewrite -(Hrun r t).
    exact (call_frame_iff (api valid) (Getattr.dispatch binding_strings known (api valid))
      (agrees valid) body args w r t).
  Qed.

  (* Although fetch changes the module, the saved callable is still
     the builtin. A failure before dispatch needs no type premise. *)
  Theorem captured mode w post :
    w ≠ EchoInstalled ->
    (evaluate_return (api true) target_table locals mode (Expr.Return request) w post <->
     evaluate_return (api true) target_table locals mode (Expr.Return raw) w post).
  Proof.
    intros H.
    pose proof (captured_getattr _ target_table locals _ _ _ _ (identifies true) mode
      (Expr.Global 0) receiver obtain (read_target 12) (succeed 2) (fetch true) w post) as Hcap.
    rewrite Hcap.
    - by rewrite (observe_at _ _ _ _ _ _ _ (target_at w)).
    - intros k fail. by rewrite (resolve_at true w) (observe_at _ _ _ _ _ _ _ (target_at w)).
    - intros f u _ k fail. by rewrite (receiver_at true u) observe_success.
    - intros. eapply invoke_path with (fn := 3) (xs := []).
      + by apply exact_local.
      + apply exact_no_args.
    - intros f u x v n t Hu [Heq ->] Ht.
      apply (target_at w) in Hu as [[= ->] ->].
      apply (fetch_at true w) in Ht as [Hn ->].
      destruct w; try done; by injection Hn as ->.
  Qed.
  (* The shadowing function returns its second argument. Replacing
     the source call with an unconditional field read returns x. *)
  Example rebound :
    exact true request EchoInstalled (Returned (ObjectValue 13)) EchoInstalled ∧
    exact true raw EchoInstalled (Returned (ObjectValue 2)) EchoInstalled.
  Proof.
    split; first exact (request_at true EchoInstalled).
    eapply exact_get with (out := Returned 2); first apply receiver_at.
    - exact (obtain_at true EchoInstalled).
    - exact (trigger_at EchoInstalled).
  Qed.

  (* The specialized field service only supports str here. Eliding
     argument validation would get stuck where the actual builtin
     raises the modeled TypeError. *)
  Example invalid_name :
    exact false request PickInstalled (Raised 6) EchoInstalled ∧
    ¬ evaluate_return (api false) target_table locals Required (Expr.Return raw)
        PickInstalled (λ _ _, True).
  Proof.
    split; first exact (request_at false PickInstalled).
    cbn [raw evaluate_return evaluate]. unfold followed.
    rewrite (receiver_at false PickInstalled) /dispatch_exit
      (obtain_at false PickInstalled) /dispatch_exit.
    cbn [obtained tagged_exit name]. rewrite /attribute_effect observe_lift.
    by intros [(r & t & H) _].
  Qed.
End AttrCaller.
