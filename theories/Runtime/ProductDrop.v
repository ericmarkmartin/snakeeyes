From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectRefinement Ledger.

(* One occurrence per temporary. Destruction is ordered and may change
   the state between releases. The pending exception is threaded through
   both, even if either release invokes callbacks. *)
Section Products.
  Context {W E A B : Type}.
  Variable first : A -> option E -> W -> W -> Prop.
  Variable second : B -> option E -> W -> W -> Prop.

  Definition combine (p : A * B) err s t :=
    ∃ u, first p.1 err s u ∧ second p.2 err u t.

  Definition optional (a : option A) err s t :=
    match a with Some x => first x err s t | None => t = s end.

  Lemma cleanup_both {C} (action : effect W C E) a b s out t :
    cleanup combine (a,b) action s out t ↔
    cleanup second b (cleanup first a action) s out t.
  Proof.
    split.
    - intros (u & H & v & Ha & Hb). exists v. split; last done. by exists u.
    - intros (v & (u & H & Ha) & Hb). exists u. split; first done. by exists v.
  Qed.

  Variable f : A -> option E -> W -> W.
  Variable g : B -> option E -> W -> W.

  Definition drop_pair (p : A * B) err s := g p.2 err (f p.1 err s).
  Definition drop_opt (a : option A) err s :=
    match a with Some x => f x err s | None => s end.

  Lemma pair_ok :
    (∀ x err s t, first x err s t ↔ t = f x err s) ->
    (∀ y err s t, second y err s t ↔ t = g y err s) ->
    ∀ p err s t, combine p err s t ↔ t = drop_pair p err s.
  Proof.
    intros Hf Hg [x y] err s t. split.
    - intros (u & Ha & Hb). apply Hf in Ha. subst u. by apply Hg in Hb.
    - intros ->. exists (f x err s). split; [by apply Hf|by apply Hg].
  Qed.

  Lemma optional_ok :
    (∀ x err s t, first x err s t ↔ t = f x err s) ->
    ∀ a err s t, optional a err s t ↔ t = drop_opt a err s.
  Proof. intros Hf [x|] err s t; last done. apply Hf. Qed.

End Products.

Section Refinement.
  Context {W E A B : Type}.
  Variable first : A -> option E -> W -> W -> Prop.
  Variable second : B -> option E -> W -> W -> Prop.

  Lemma sub_pair left right :
    subrelease left first -> subrelease right second ->
    subrelease (combine left right) (combine first second).
  Proof.
    intros Hl Hr p err s t (u & Ha & Hb). exists u. split; [by apply Hl|by apply Hr].
  Qed.

  Lemma sub_optional left :
    subrelease left first -> subrelease (optional left) (optional first).
  Proof. intros Hl [x|] err s t; last done. apply Hl. Qed.
End Refinement.

Section Counted.
  Context {S E A B : Type} `{Countable Id}.
  Variable left : A -> gmultiset Id.
  Variable right : B -> gmultiset Id.

  Definition both_roots (p : A * B) := left p.1 ⊎ right p.2.
  Definition opt_roots (a : option A) :=
    match a with Some x => left x | None => ∅ end.

  Lemma consume_both (first : A -> option E -> S -> S -> Prop) second f g :
    consumes left first f -> consumes right second g ->
    consumes both_roots (combine first second) (combine f g).
  Proof.
    intros Hl Hr [x y] err s rs t ts. rewrite /both_roots /=.
    have Hswap : rs ⊎ (left x ⊎ right y) = (rs ⊎ right y) ⊎ left x by multiset_solver.
    rewrite Hswap. split.
    - intros ([u us] & Ha & Hb). apply Hl in Ha as [Ha ->]. apply Hr in Hb as [Hb ->].
      split; last done. by exists u.
    - intros [(u & Ha & Hb) ->]. exists (u,rs ⊎ right y). split; [by apply Hl|by apply Hr].
  Qed.

  Lemma consume_optional (first : A -> option E -> S -> S -> Prop) f :
    consumes left first f -> consumes opt_roots (optional first) (optional f).
  Proof.
    intros Hf [x|] err s rs t ts; first apply Hf.
    rewrite /= right_id. split; [by intros [= -> ->]|by intros [-> ->]].
  Qed.
End Counted.
