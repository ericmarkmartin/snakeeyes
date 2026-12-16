From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame ExpressionExact ExpressionSequence ExpressionInterop FlowPath.

Section Attributes.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.
  Variable locals : list (Name * datum Id).
  Local Notation path e w op t := (expression_path api table mode locals e w op t).
  Local Notation lookup := (lookup_field api).

  (* A failing receiver skips name evaluation. The lookup runs only
     after a successful name, in its resulting world. A universal
     proof must justify every reachable continuation individually. *)
  Lemma computed_field_path receiver key read (name : Id -> effect W Id Id) w u :
    path receiver w read u ->
    (∀ x t, read u (Returned x) t -> path key t (name x) t) ->
    (mode = Required -> ∀ x t, read u (Returned x) t ->
      (∃ r v, chain (name x) (lookup x) t r v) ∧
      (∀ n v, name x t (Returned n) v -> ∃ r z, lookup x n v r z)) ->
    path (Expr.GetAttr receiver key) w (chain read (λ x,chain (name x) (lookup x))) u.
  Proof.
    intros Hx Hkey Hready k fail. cbn [evaluate]. unfold followed.
    rewrite Hx observe_chain; last by intros Hr x t Ht; apply (Hready Hr x t Ht).
    apply observe_reachable. intros x t Ht.
    rewrite (Hkey x t Ht) observe_chain; last by intros Hr; apply (Hready Hr x t Ht).
    apply observe_reachable. intros n v Hv. by rewrite /attribute_effect observe_lift.
  Qed.

  (* Literal names and saved string identities need no intermediate
     effect in the final summary, but they still use object lookup. *)
  Lemma saved_field_path receiver key read n w u :
    path receiver w read u ->
    (∀ x t, read u (Returned x) t ->
      expression_at api table locals key t (Returned (ObjectValue n)) t) ->
    (mode = Required -> ∀ x t, read u (Returned x) t -> ∃ r z, lookup x n t r z) ->
    path (Expr.GetAttr receiver key) w (chain read (λ x, lookup x n)) u.
  Proof.
    intros Hx Hkey Hready k fail. cbn [evaluate]. unfold followed.
    rewrite Hx observe_chain; last done.
    apply observe_reachable. intros x t Ht.
    by rewrite (Hkey x t Ht) /dispatch_exit /attribute_effect observe_lift.
  Qed.
End Attributes.

(* Read off completed object-valued calls of the checked frame from
   an evaluation summary, including exact exceptions and end worlds. *)
Theorem frame_path_execution `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    (body : expression_body Name Id) xs e w op u :
  is_Some (lower_frame body xs) ->
  body_statement body = Expr.Return e ->
  expression_path api (body_pool body) Possible (body_locals body xs) e w op u ->
  ∀ r t, frame_execution body api xs w r t <-> op u r t.
Proof.
  intros [ops Hlower] He Hpath r t.
  rewrite (frame_execution_source _ _ _ _ _ _ _ Hlower) He /evaluate_return Hpath.
  split.
  - intros ([x|err] & mid & Hop & Hpost); destruct r;
      cbn in Hpost; destruct Hpost as [Heq Ht]; simplify_eq; done.
  - intros Hop. exists r,t. split; first done. by destruct r.
Qed.
