From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionFrame ExpressionExact ExpressionReach
  ExpressionContext FrameExact ContextAgreement GetattrGuard GetattrContext GetattrModel
  GetattrCases SavedGlobalModel SavedGlobalProgram.

Import AttrSite AttrCaller.

Module AttrNested.
  (* return target(target(x, fetch()), target(x, fetch()))

     The outside callable and the first argument's callable have both
     been captured when fetch changes the namespace. The second inner
     call resolves the same name under its new binding. *)
  Definition callee := Expr.Global (Name := String.string) 0.
  Definition first := Site.Argument callee [] Site.Hole [request].
  Definition second := Site.Argument callee [request] Site.Hole [].
  Definition nested := Expr.Call callee [request;request].
  Definition partial := Expr.Call callee [raw;request].
  Definition summary := Expr.GetAttr raw request.
  Definition stale := Expr.Call callee [raw;raw].
  Definition ops := LoadNameLiteral 0 :: ResolveGlobal ::
    code ++ code ++ [InvokeObject 2].

  Example lowered : lower_return (frame_layout target_table locals) (Expr.Return nested) = Some ops.
  Proof. reflexivity. Qed.

  Local Notation eqv := (Site.equivalent (api true) target_table locals).
  Local Notation enters := (Site.reaches (api true) target_table locals).
  Local Notation source := (expression_at (api true) target_table locals).
  Local Notation obj := (tagged_exit ObjectValue).

  Lemma before_first w t : enters first w t -> t = w.
  Proof.
    intros (g & u & vs & v & Hf & Hvs & ->).
    unfold Prefix.returns, Prefix.expression in Hf.
    rewrite (resolve_at true w) /dispatch_exit in Hf.
    change ([] = vs ∧ u = v) in Hvs. naive_solver.
  Qed.

  Lemma first_summary w : w ≠ EchoInstalled -> eqv nested partial w.
  Proof.
    intros Hw.
    apply (contextual_getattr _ target_table locals _ _ _ _ (identifies true)
      first callee receiver obtain w).
    intros t Ht. apply before_first in Ht as ->.
    exists (selected_target w). split; first apply resolve_at.
    intros x u n v Hx Hn.
    unfold Prefix.returns, Prefix.expression in Hx,Hn.
    rewrite (receiver_at true w) /dispatch_exit in Hx. destruct Hx as [[= <-] <-].
    rewrite (obtain_at true w) /dispatch_exit in Hn.
    destruct w; try done. by destruct Hn as [[= <-] <-].
  Qed.

  Lemma raw_at w : w ≠ EchoInstalled ->
    source raw w (obj (reply true w)) EchoInstalled.
  Proof.
    intros Hw. eapply summary_exact; last exact (request_at true w).
    apply Site.as_return. intros mode post. symmetry. by apply captured.
  Qed.

  Lemma outside_summary w : w ≠ EchoInstalled -> eqv partial summary w.
  Proof.
    intros Hw. apply (getter_summary _ _ _ _ _ _ _ (identifies true)
      callee raw request w (selected_target w)); first apply resolve_at.
    intros x u n v Hx Hn. unfold Prefix.returns, Prefix.expression in Hx,Hn.
    rewrite (raw_at w Hw) /dispatch_exit in Hx.
    destruct w; try done. destruct Hx as [[= <-] <-].
    rewrite (request_at true EchoInstalled) /dispatch_exit in Hn.
    by destruct Hn as [[= <-] <-].
  Qed.

  Theorem contextual w : w ≠ EchoInstalled -> eqv nested summary w.
  Proof.
    intros Hw mode k fail. transitivity (evaluate (api true) target_table locals mode partial w k fail).
    - exact (first_summary w Hw mode k fail).
    - exact (outside_summary w Hw mode k fail).
  Qed.

  (* Exactly one world can reach the second occurrence after an
     initial builtin lookup. An exception in the first name skips it. *)
  Lemma second_world abort t :
    enters second (original_binding abort) t <-> abort = false ∧ t = EchoInstalled.
  Proof.
    split.
    - intros (g & u & vs & v & Hf & Hvs & ->).
      unfold Prefix.returns, Prefix.expression in Hf.
      rewrite (resolve_at true (original_binding abort)) /dispatch_exit in Hf.
      destruct Hf as [_ <-].
      unfold Prefix.returns, Prefix.arguments in Hvs. cbn [evaluate_all] in Hvs.
      rewrite /followed (request_at true (original_binding abort)) /dispatch_exit in Hvs.
      by destruct abort; [done|destruct Hvs as [_ <-]].
    - intros [-> ->]. exists (ObjectValue 5),PickInstalled,[ObjectValue 2],EchoInstalled.
      split.
      + unfold Prefix.returns, Prefix.expression. by rewrite (resolve_at true PickInstalled).
      + split; last done. unfold Prefix.returns, Prefix.arguments. cbn [evaluate_all].
        by rewrite /followed (request_at true PickInstalled).
  Qed.
End AttrNested.
