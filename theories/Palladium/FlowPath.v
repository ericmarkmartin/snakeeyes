From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionSequence ExpressionInterop ExpressionExact ExpressionFrame Flow FlowRuns.

(* Summarize a piece of source by an object-returning effect. The
   operation starts at u, after any exact prefix starting at w. *)
Section Summary.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.
  Local Notation obj x := (Returned (ObjectValue x)).

  Definition expression_path locals e w (op : effect W Id Id) u :=
    ∀ k fail, evaluate (Name:=Name) api table locals mode e w k fail <->
      observe_effect mode op u (λ x, k (ObjectValue x)) fail.

  Lemma invoke_path locals f args w fn mid xs u :
    expression_at api table locals f w (obj fn) mid ->
    arguments_at api table locals args mid (Returned xs) u ->
    expression_path locals (Expr.Call f args) w (call_object api fn xs) u.
  Proof.
    intros Hf Hargs k fail. cbn [evaluate]. unfold followed.
    by rewrite Hf /dispatch_exit Hargs /dispatch_exit /call_effect as_objects_values observe_lift.
  Qed.

  Lemma field_path locals x key w recv mid name u :
    expression_at api table locals x w (obj recv) mid ->
    expression_at api table locals key mid (obj name) u ->
    expression_path locals (Expr.GetAttr x key) w (lookup_field api recv name) u.
  Proof.
    intros Hx Hkey k fail. cbn [evaluate]. unfold followed.
    by rewrite Hx /dispatch_exit Hkey /dispatch_exit /attribute_effect observe_lift.
  Qed.

  Variable boolean : Id -> option bool.
  Definition flow_path locals path w (op : effect W Id Id) u :=
    ∀ post, evaluate_flow (Name:=Name) api boolean table mode path locals w post <->
      observe_effect mode op u (λ x, post (obj x)) (λ e, post (Raised e)).

  Lemma finish_path locals e w op u :
    expression_path locals e w op u ->
    flow_path locals (Flow.Finish (Expr.Return e)) w op u.
  Proof. intros H post. apply H. Qed.

  (* A failed initializer skips the rest. On success, run the
     continuation with the actual alias and updated world. *)
  Lemma save_path locals x e tail w op u (next : Id -> effect W Id Id) :
    expression_path locals e w op u ->
    (∀ v t, op u (Returned v) t ->
      flow_path ((x,ObjectValue v)::locals) tail t (next v) t) ->
    (mode = Required -> ∀ v t, op u (Returned v) t -> ∃ r a, next v t r a) ->
    flow_path locals (Flow.Save x e tail) w (chain op next) u.
  Proof.
    intros He Htail Hen post. cbn [evaluate_flow]. rewrite He observe_chain; last done.
    apply observe_reachable. intros v t H. by apply Htail.
  Qed.

  Lemma raise_path locals e w err u :
    expression_at api table locals e w (Raised err) u ->
    flow_path locals (Flow.Finish (Expr.Return e)) w (λ v r t, r = Raised err ∧ t = v) u.
  Proof.
    intros He post. cbn [evaluate_flow evaluate_return]. rewrite He.
    by rewrite (observe_at _ _ u (Raised err) u _ _ (λ _ _, iff_refl _)).
  Qed.
End Summary.

Theorem path_execution `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    boolean (body : Flow.routine Name Id) xs w op u :
  is_Some (lower_routine body xs) ->
  flow_path api (Flow.table body) Possible boolean (body_locals (Flow.header body) xs)
    (Flow.entry body) w op u ->
  ∀ r t, flow_execution body api boolean xs w r t <-> op u r t.
Proof.
  intros Hlower Hpath r t. rewrite /flow_execution /evaluate_routine Hpath.
  split.
  - intros [_ ([v|err] & t' & Hop & Hpost)]; destruct r;
      cbn in Hpost; destruct Hpost as [Heq ->]; simplify_eq; done.
  - intros Hop. split; first done. exists r,t. split; first done. by destruct r.
Qed.
