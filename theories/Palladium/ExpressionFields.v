From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CodeNames Text.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower.

Definition return_field {Name} (receiver : Name) i :=
  Expr.Return (Expr.GetAttr (Expr.Local receiver) (Expr.NameLiteral i)).
Definition return_attribute {Name} (receiver name : Name) :=
  Expr.Return (Expr.GetAttr (Expr.Local receiver) (Expr.Local name)).

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable receiver : Name.
  Variable x : Id.
  Hypothesis self : fetch receiver locals = Some (ObjectValue x).
  Local Notation source := (evaluate_return api table locals).
  Local Notation lookup := (lookup_field api x).
  Local Notation yes post := (λ v, post (Returned (ObjectValue v))).
  Local Notation no post := (λ e, post (Raised e)).

  (* Both source forms dispatch with the actual name identity, even
     when two strings have identical text. *)
  Theorem evaluate_field i n key mode w post :
    name_at (name_literals table) i = Some (n,key) ->
    (source mode (return_field receiver i) w post <->
      observe_effect mode (lookup n) w (yes post) (no post)).
  Proof.
    intros Hi. cbn [return_field evaluate_return evaluate followed].
    rewrite self (name_index _ _ _ _ Hi) /= !observe_success.
    exact (observe_lift ObjectValue (lookup n) mode w (λ v, post (Returned v)) (no post)).
  Qed.

  Theorem evaluate_attribute name n mode w post :
    fetch name locals = Some (ObjectValue n) ->
    (source mode (return_attribute receiver name) w post <->
      observe_effect mode (lookup n) w (yes post) (no post)).
  Proof.
    intros Hname. cbn [return_attribute evaluate_return evaluate followed].
    rewrite self Hname /= !observe_success. exact (observe_lift ObjectValue (lookup n) mode w (λ v, post (Returned v)) (no post)).
  Qed.

  Corollary literal_dynamic_agree name i n key mode w post :
    name_at (name_literals table) i = Some (n,key) ->
    fetch name locals = Some (ObjectValue n) ->
    (source mode (return_field receiver i) w post <->
      source mode (return_attribute receiver name) w post).
  Proof. intros Hi Hn. by rewrite (evaluate_field _ _ _ _ _ _ Hi) (evaluate_attribute _ _ _ _ _ Hn). Qed.

  Theorem field_exact i n key mode w out after post :
    name_at (name_literals table) i = Some (n,key) ->
    effect_at (lookup n) w out after ->
    (source mode (return_field receiver i) w post <->
      post (tagged_exit ObjectValue out) after).
  Proof.
    intros Hi Hstep. rewrite (evaluate_field _ _ _ _ _ _ Hi) (observe_at _ _ _ _ _ _ _ Hstep).
    by destruct out.
  Qed.
End Source.

(* Specializing a literal field to its spelling is a separate proof
   obligation. The table's index gives a name identity on its own. *)
Lemma field_spelling {W Id E} (tm : text_model W Id E) (t : pools Id) w i n key :
  names_valid tm w (name_literals t) ->
  name_at (name_literals t) i = Some (n,key) ->
  n ∈ pool_roots t ∧ valid_text key ∧ payload tm w n = Some key.
Proof.
  intros Hvalid Hi. split.
  - apply elem_of_app. right. eapply list_elem_of_lookup_2. exact (name_index _ _ _ _ Hi).
  - exact (name_payload _ _ _ _ _ _ Hvalid Hi).
Qed.
