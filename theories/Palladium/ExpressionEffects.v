From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup.
From SnakeEyes.Palladium Require Import Expression ExpressionEval.

(* Old models that classify exceptions abstractly can supply the
   object identity used for each class. An identity-valued runtime
   uses get model Attribute directly and needs no such conversion. *)
Definition name_exception {A E Id} (repr : E -> Id) (out : api_result A E) :=
  match out with Returned v => Returned v | Raised e => Raised (repr e) end.
Definition expose_errors {W A E Id} (repr : E -> Id) (op : effect W A E)
    : effect W A Id :=
  λ w r after, ∃ out, op w out after ∧ r = name_exception repr out.

Lemma expose_errors_at {W A E Id} (repr : E -> Id) (op : effect W A E) w out after :
  effect_at op w out after ->
  effect_at (expose_errors repr op) w (name_exception repr out) after.
Proof.
  intros H r next. split.
  - intros (v & Hop & ->). by apply H in Hop as [-> ->].
  - intros [-> ->]. exists out. split; [by apply H|done].
Qed.

Section Lift.
  Context {W Id A : Type}.
  Variable tag : A -> datum Id.
  Variable op : effect W A Id.

  Definition tagged_exit (r : api_result A Id) : expression_result Id :=
    match r with Returned v => Returned (tag v) | Raised e => Raised e end.

  Lemma lift_value_exact w r after :
    lift_value tag op w r after <->
    ∃ out, op w out after ∧ r = tagged_exit out.
  Proof.
    split.
    - intros ([v|e] & mid & Ha & Hr); destruct Hr as [-> ->]; by eexists.
    - intros (out & Ha & ->). exists out, after. by destruct out.
  Qed.

  Lemma lift_value_at w out after :
    effect_at op w out after -> effect_at (lift_value tag op) w (tagged_exit out) after.
  Proof.
    intros H r next. rewrite lift_value_exact. split.
    - intros (v & Hop & ->). by apply H in Hop as [-> ->].
    - intros [-> ->]. exists out. split; [by apply H|done].
  Qed.

  Lemma observe_lift mode w k fail :
    observe_effect mode (lift_value tag op) w k fail <->
    observe_effect mode op w (λ v, k (tag v)) fail.
  Proof.
    destruct mode; split.
    - intros (r & after & Hr & Hpost). apply lift_value_exact in Hr as (out & Ha & ->).
      exists out, after. by destruct out.
    - intros (out & after & Ha & Hpost). exists (tagged_exit out), after.
      split; [apply lift_value_exact; by exists out|by destruct out].
    - intros [(r & after & Hr) Hnext]. split.
      + apply lift_value_exact in Hr as (out & Ha & ->). by exists out, after.
      + intros out next Ha. have Hcall : lift_value tag op w (tagged_exit out) next.
        { apply lift_value_exact. by exists out. }
        specialize (Hnext _ _ Hcall). by destruct out.
    - intros [(out & after & Ha) Hnext]. split.
      + exists (tagged_exit out), after. apply lift_value_exact. by exists out.
      + intros r next Hr. apply lift_value_exact in Hr as (v & Hv & ->).
        specialize (Hnext _ _ Hv). by destruct v.
  Qed.
End Lift.

Section Field.
  Context {W Id E : Type}.
  Variable model : lookup_model W Id E.
  Variable repr : E -> Id.

  Definition dynamic_attribute x key := expose_errors repr (get model Attribute x key).

  Lemma dynamic_attribute_at x key w out after :
    effect_at (get model Attribute x key) w out after ->
    effect_at (dynamic_attribute x key) w (name_exception repr out) after.
  Proof. apply expose_errors_at. Qed.
End Field.
