From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed ParseArgs
  TupleView GraphArguments ArgumentChoice.

(* The ordinary optional selector may fall back to its receiver.
   Here success must have actually produced the first word. *)
Definition gives_first {O E} (r : report O E) (out : api_result O E) :=
  match out with
  | Returned x => status r = Returned tt ∧ ∃ more, writes r = Some x :: more
  | Raised e => status r = Raised e ∧ writes r = []
  end.

Lemma first_determined {O E} t (r : report O E) out :
  gives_first r out -> out = selected t r.
Proof.
  destruct out as [x|e]; unfold selected.
  - intros [Hs [more Hw]]. by rewrite Hs Hw.
  - intros [Hs _]. by rewrite Hs.
Qed.

Section Relation.
  Context {W O E : Type}.
  Variable m : parser W O E.
  Variable p : pattern.
  Variable t : O.

  Definition first_object : effect W O E :=
    λ w out after, ∃ r, parse m TupleInput p (Some t) w r after ∧ gives_first r out.

  Lemma required_first w r after :
    0 < required p -> parse m TupleInput p (Some t) w r after ->
    gives_first r (selected t r).
  Proof.
    intros Hreq Hrun. destruct (status r) as [[]|e] eqn:Hs; last first.
    { rewrite /selected Hs. split; first done.
      by eapply (positional_failure _ _ _ _ _ _ _ _ Hrun). }
    destruct (unpack_success m (required p) (arity p) t w r after Hrun Hs)
      as ([|x xs] & _ & [Hmin _] & -> & _); first by simpl in Hmin; lia.
    split; first done. by eexists.
  Qed.

  Lemma first_from_tuple w x after :
    first_object w (Returned x) after ->
    ∃ tail, contents (arrays m) TuplePayload w t = Some (x :: tail) ∧ after = w.
  Proof.
    intros (r & Hrun & Hs & more & Hwrite).
    destruct (unpack_success m (required p) (arity p) t w r after Hrun Hs)
      as ([|y xs] & Hrow & _ & -> & ->); first done.
    simpl in Hwrite. injection Hwrite as -> _. by exists xs.
  Qed.
End Relation.

Section Graph.
  Context `{Countable Id}.
  Variable system typ : Id.
  Local Notation model := (arguments system typ).

  Definition receipt p h t :=
    publish system typ (unpack model (required p) (arity p) h t).

  Definition head_result p h t := selected t (receipt p h t).

  Lemma receipt_exact p h t r after :
    parse model TupleInput p (Some t) h r after <-> r = receipt p h t ∧ after = h.
  Proof. apply complete_exact. Qed.

  Lemma receipt_first p h t :
    0 < required p -> gives_first (receipt p h t) (head_result p h t).
  Proof.
    intros Hreq. apply (required_first model p t h _ h Hreq).
    by apply receipt_exact.
  Qed.

  Theorem first_exact p h t :
    0 < required p -> effect_at (first_object model p t) h (head_result p h t) h.
  Proof.
    intros Hreq out after. split.
    - intros (r & Hrun & Hfirst). apply receipt_exact in Hrun as [-> ->].
      split; last done. by apply first_determined.
    - intros [-> ->]. exists (receipt p h t). split; first by apply receipt_exact.
      by apply receipt_first.
  Qed.

  Lemma first_live p h t x :
    0 < required p -> heap_closed h -> head_result p h t = Returned x -> live h x.
  Proof.
    intros Hreq Hclosed Hx.
    have Hrun := proj2 (first_exact p h t Hreq (Returned x) h) (conj (eq_sym Hx) eq_refl).
    destruct (first_from_tuple _ _ _ _ _ _ Hrun) as (tail & Htuple & _).
    have Hlive := tuple_live h t (x :: tail) Hclosed Htuple.
    by inversion Hlive.
  Qed.
End Graph.
