From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Lookup.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionSequence ExpressionInterop ExpressionExact FlowPath GetattrGuard.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable strings : text_model W Id Id.
  Variable known : W -> Id -> bool.
  Variable model : lookup_model W Id Id.
  Variable bad_arity : list Id -> W -> Id -> W -> Prop.
  Hypothesis Hguard : Getattr.evidence strings known api model bad_arity.
  Variable mode : observation.
  Local Notation path := (expression_path api table mode locals).
  Local Notation run := (evaluate_return api table locals mode).
  Local Notation attr f x name := (Expr.Return (Expr.Call f [x;name])).

  (* This is a semantic rule for the caller, including failures during
     callee, receiver or name evaluation. It does not erase resolution
     or remove the captured callable root in the machine. The hit test
     is required only at reachable invocations. *)
  Theorem captured_getattr callee receiver key resolve recv fetch w post :
    path callee w resolve w ->
    (∀ f u, resolve w (Returned f) u -> path receiver u recv u) ->
    (∀ f u x v, resolve w (Returned f) u -> recv u (Returned x) v ->
       path key v fetch v) ->
    (∀ f u x v n t, resolve w (Returned f) u -> recv u (Returned x) v ->
       fetch v (Returned n) t -> Getattr.candidate strings known f [x;n] t = Some (x,n)) ->
    (run (attr callee receiver key) w post <->
      observe_effect mode resolve w
        (λ _ u, run (Expr.Return (Expr.GetAttr receiver key)) u post)
        (λ e, post (Raised e))).
  Proof.
    intros Hf Hx Hkey Hhit. cbn [evaluate_return evaluate evaluate_all]. unfold followed.
    rewrite Hf. apply observe_reachable. intros f u Hu.
    rewrite !(Hx _ _ Hu). apply observe_reachable. intros x v Hv.
    rewrite !(Hkey _ _ _ _ Hu Hv). apply observe_reachable. intros n t Ht.
    specialize (Hhit _ _ _ _ _ _ Hu Hv Ht).
    apply Getattr.hit in Hhit as (_ & Hknown & Htext).
    change (observe_effect mode (lift_value ObjectValue (call_object api f [x;n])) t
      (λ y,post (Returned y)) (λ e,post (Raised e)) <->
      observe_effect mode (lift_value ObjectValue (lookup_field api x n)) t
      (λ y,post (Returned y)) (λ e,post (Raised e))).
    rewrite !observe_lift. apply observe_same. intros out after.
    exact (Getattr.specialized_pair strings known api model bad_arity f x n t out after
      Hguard Hknown Htext).
  Qed.
End Source.
