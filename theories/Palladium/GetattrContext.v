From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Lookup.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionSequence ExpressionInterop ExpressionExact ExpressionReach ExpressionContext
  GetattrGuard.

Section Field.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable strings : text_model W Id Id.
  Variable known : W -> Id -> bool.
  Variable model : lookup_model W Id Id.
  Variable bad_arity : list Id -> W -> Id -> W -> Prop.
  Hypothesis Hguard : Getattr.evidence strings known api model bad_arity.
  Local Notation success e := (Prefix.returns (Prefix.expression api table locals e)).
  Local Notation same := (Site.equivalent api table locals).

  (* This shortcut needs a callee evaluation with no visible effect.
     For an effectful callee, captured_getattr retains its evaluation.
     The actual guarded machine always executes the original code. *)
  Theorem getter_summary callee receiver key w f :
    expression_at api table locals callee w (Returned (ObjectValue f)) w ->
    (∀ x u n v, success receiver w (ObjectValue x) u ->
      success key u (ObjectValue n) v ->
      Getattr.candidate strings known f [x;n] v = Some (x,n)) ->
    same (Expr.Call callee [receiver;key]) (Expr.GetAttr receiver key) w.
  Proof.
    intros Hf Hguarded mode k fail. cbn [evaluate evaluate_all]. unfold followed.
    rewrite Hf /dispatch_exit.
    apply (Prefix.reachable _ (Prefix.expression_law api table locals receiver)).
    intros x u Hx. apply (Prefix.reachable _ (Prefix.expression_law api table locals key)).
    intros n v Hn. destruct x as [x|z], n as [n|i]; try done.
    specialize (Hguarded x u n v Hx Hn).
    apply Getattr.hit in Hguarded as (_ & Hknown & Htext).
    change (observe_effect mode (lift_value ObjectValue (call_object api f [x;n])) v k fail <->
      observe_effect mode (lift_value ObjectValue (lookup_field api x n)) v k fail).
    rewrite !observe_lift. apply observe_same. intros out t.
    exact (Getattr.specialized_pair _ _ _ _ _ _ _ _ _ _ _ Hguard Hknown Htext).
  Qed.

  (* The same syntax may denote a different callable when repeated in
     a later position. Check only this occurrence, at each world that
     can actually reach it. Receiver and key may themselves call out. *)
  Theorem contextual_getattr c callee receiver key w :
    (∀ t, Site.reaches api table locals c w t ->
      ∃ f, expression_at api table locals callee t (Returned (ObjectValue f)) t ∧
        ∀ x u n v, success receiver t (ObjectValue x) u ->
          success key u (ObjectValue n) v ->
          Getattr.candidate strings known f [x;n] v = Some (x,n)) ->
    same (Site.plug c (Expr.Call callee [receiver;key]))
      (Site.plug c (Expr.GetAttr receiver key)) w.
  Proof.
    intros H. apply Site.substitute. intros t Ht.
    destruct (H _ Ht) as (f & Hf & Hnames). by eapply getter_summary.
  Qed.
End Field.
