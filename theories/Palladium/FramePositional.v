From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionMachine
  ExpressionEffects ExpressionLower ExpressionFrame FrameCheck FrameChecked.

Local Open Scope string_scope.

Definition positional_body {Name Id} (code : Id) (params : list Name) fn args :=
  Body code params (Pools [] [])
    (Expr.Return (Expr.Call (Expr.Local fn) (Expr.Local <$> args))).

Section Positional.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).

  Definition supplied names xs :=
    Forall2 (λ name x, fetch name locals = Some (ObjectValue x)) names xs.

  Lemma positional_arguments names xs mode w k fail :
    supplied names xs ->
    (evaluate_all (evaluate api table locals mode) (Expr.Local <$> names) w k fail <->
      k (ObjectValue <$> xs) w).
  Proof.
    induction 1 as [|name x names xs Hname _ IH] in k |- *; first done.
    cbn [fmap list_fmap evaluate_all evaluate followed]. rewrite Hname /= observe_success.
    by apply IH.
  Qed.

  Lemma positional_evaluate fn args f xs mode w post :
    fetch fn locals = Some (ObjectValue f) -> supplied args xs ->
    (evaluate_return api table locals mode
       (Expr.Return (Expr.Call (Expr.Local fn) (Expr.Local <$> args))) w post <->
     observe_effect mode (call_object api f xs) w
       (λ v, post (Returned (ObjectValue v))) (λ e, post (Raised e))).
  Proof.
    intros Hf Hargs. cbn [evaluate_return evaluate followed].
    rewrite Hf. cbn [option_effect]. rewrite observe_success. unfold followed.
    rewrite (positional_arguments _ _ _ _ _ _ Hargs).
    have Hobjects : as_objects (ObjectValue <$> xs) = Some xs.
    { clear Hargs. induction xs; first done. by rewrite fmap_cons /= IHxs. }
    rewrite /call_effect Hobjects.
    exact (observe_lift ObjectValue (call_object api f xs) mode w
      (λ v, post (Returned v)) (λ e, post (Raised e))).
  Qed.
End Positional.

(* A precise effect theorem independent of the target implementation.
   Different actual arguments may come from the same local. Distinct
   locals may also hold the very same identity. *)
Theorem positional_execution `{EqDecision Name} {W Id}
    (api : expression_runtime W Id) code (params : list Name) fn args xs instructions f values w r after :
  let body := positional_body code params fn args in
  lower_frame body xs = Some instructions ->
  fetch fn (body_locals body xs) = Some (ObjectValue f) ->
  supplied (body_locals body xs) args values ->
  (frame_execution body api xs w r after <-> call_object api f values w r after).
Proof.
  intros body Hlower Hf Hargs.
  rewrite (frame_execution_source _ _ _ _ _ _ _ Hlower).
  cbn [body body_statement positional_body].
  rewrite (positional_evaluate _ _ _ _ _ _ _ _ _ _ Hf Hargs).
  split.
  - intros ([v|e] & next & Hrun & Hpost); destruct r; simpl in Hpost;
      destruct Hpost as [Heq Hstate]; simplify_eq; done.
  - intros Hrun. exists r, after. split; first done. by destruct r.
Qed.

(* def fanout(fn, x): return fn(x, ..., x) at any static arity n. *)
Definition fanout {Id} (code : Id) n :=
  positional_body code ["fn";"x"] "fn" (replicate n "x").
Definition fanout_code n := ReadLocal 0 :: replicate n (ReadLocal 1) ++ [InvokeObject n].

Lemma lower_fanout {Id} (code f x : Id) n :
  lower_frame (fanout code n) [f;x] = Some (fanout_code n).
Proof.
  have Hargs : emit_each (emit_expression (Layout ["fn";"x"] 0 0))
      (Expr.Local <$> replicate n "x") = Some (replicate n (ReadLocal 1)).
  { induction n; first done.
    cbn [replicate fmap list_fmap emit_each]. by rewrite IHn. }
  change (join_code (Some [ReadLocal 0]) (join_code
    (emit_each (emit_expression (Layout ["fn";"x"] 0 0)) (Expr.Local <$> replicate n "x"))
    (Some [InvokeObject (length (Expr.Local <$> replicate n "x"))])) = Some (fanout_code n)).
  by rewrite Hargs length_fmap length_replicate.
Qed.

Lemma checked_fanout {Id} (code : Id) n : check_frame (fanout code n) 2 = true.
Proof.
  apply (proj2 (check_frame_iff _ [code;code])).
  split; first by eexists; apply lower_fanout.
  change (true && forallb call_fragment (Expr.Local <$> replicate n "x") = true).
  by induction n.
Qed.

Example fanout_wrong_arity {Id} (code : Id) n : check_frame (fanout code n) 1 = false.
Proof. reflexivity. Qed.

Theorem fanout_execution {W Id} (api : expression_runtime W Id) code f x n w r after :
  frame_execution (fanout code n) api [f;x] w r after <->
    call_object api f (replicate n x) w r after.
Proof.
  apply (positional_execution _ _ _ _ _ _ _ _ _ _ _ _ (lower_fanout _ _ _ n) eq_refl).
  change (Forall2 (λ name y, fetch name
    [("fn",ObjectValue f); ("x",ObjectValue x)] = Some (ObjectValue y))
    (replicate n "x") (replicate n x)).
  induction n; by constructor.
Qed.
