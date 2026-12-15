From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  IteratorAcquisition ListConversion.

(* The outer conversion owns one iterator. The list service can in turn
   acquire and release its own iterator, or use a built-in storage path. *)
Record conversion_program (W O E : Type) := ConversionProgram {
  open_input : O -> program W O E;
  catches : E -> bool;
  make_list : O -> program W O E;
  dispose : O -> option E -> W -> W
}.
Arguments ConversionProgram {W O E} _ _ _ _.
Arguments open_input {W O E} _.
Arguments catches {W O E} _.
Arguments make_list {W O E} _.
Arguments dispose {W O E} _.

Definition diagnostic (W O E : Type) := O -> E -> W -> E * W.

Section Conversion.
  Context {W O E : Type}.
  Variable p : conversion_program W O E.
  Variable explain : diagnostic W O E.
  Local Notation release := (dispose p).
  Local Notation test := (catches p).

  Definition model :=
    ListConversion (λ x, related (open_input p x)) test
      (λ it, related (make_list p it)) (released release).
  Definition diagnosis x e := reported (explain x e).

  Definition checked x : program W O E := λ w,
    match open_input p x w with
    | (Raised e,mid) => if test e then fail (explain x e) mid else (Raised e,mid)
    | success => success
    end.
  Definition transfer mode x :=
    match mode with
    | BorrowInput => checked x
    | ConsumeInput => cleanup_with release x (checked x)
    end.
  Definition run mode x :=
    bind (transfer mode x) (λ it, cleanup_with release it (make_list p it)).

  Lemma checked_ok x :
    implements (checked_get (first_iter model) test diagnosis x) (checked x).
  Proof.
    intros w. have Hget := related_ok (open_input p x) w.
    rewrite /checked. destruct (open_input p x w) as [[it|e] mid]; simpl in Hget.
    - by apply checked_at.
    - destruct (test e) eqn:Hmatch.
      + apply (replaced_at _ _ _ _ _ e mid); [exact Hget|done|by intros].
      + exact (preserved_at _ _ _ _ _ _ _ Hget Hmatch).
  Qed.

  Lemma transfer_ok mode x :
    implements (handoff model diagnosis mode x) (transfer mode x).
  Proof.
    destruct mode; first apply checked_ok.
    exact (cleanup_ok release x _ _ (checked_ok x)).
  Qed.

  Lemma run_ok mode x :
    implements (convert model diagnosis mode x) (run mode x).
  Proof.
    apply bind_ok; first apply transfer_ok.
    intros it. exact (cleanup_ok release it _ _ (related_ok (make_list p it))).
  Qed.

  (* A conversion can require a shape test after releasing the first
     iterator. This condition leaves the released world unconstrained
     except for the observed predicate of the result. *)
  Variable plain : W -> O -> bool.
  Definition shaped := forall it w y mid, make_list p it w = (Returned y,mid) ->
    plain (release it None mid) y = true.

  Lemma result_shape mode x w y after :
    shaped -> convert model diagnosis mode x w (Returned y) after -> plain after y = true.
  Proof.
    intros Hshape Hrun. apply successful in Hrun as (it & mid & last & _ & [Hy Hnext] & ->).
    apply (Hshape it mid y last). by rewrite Hy Hnext -surjective_pairing.
  Qed.
End Conversion.
