From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Truth Indexed ParseUnits ParseSimple ParseScalars
  ParseGrouping ParseNested ParseGroupSteps.

Definition pair {A} (a b : A) := Field a (Field b EndFields).
Definition nested {A} (a b : A) := Field a (Group (Field b EndFields) EndFields).

Section Truth.
  Context {W O E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable sm : scalar_model W O E.
  Local Notation values := (scalars sm).
  Local Notation one := (immediate values).
  Local Notation field := (leaf one Predicate).
  Local Notation read := (sequence_read (sequence ops)).
  Local Notation ok := (Returned tt).
  Local Notation flag := (truth_int IsTrue).
  Local Notation wrote := (λ b, Wrote (flag b) false).
  Local Notation result := (answer Z E).
  Local Notation parsed := (parse ops one values).

  Lemma truth_ok x w ps after :
    field x w ps ok after <->
    exists b, truth sm x w (Returned b) after /\ ps = [wrote b].
  Proof.
    rewrite leaf_ok. split.
    - intros (n & clean & (r & He & H) & ->).
      apply truth_exact in H as ([b|e] & Ht & ->); last done.
      injection He as -> ->. by exists b.
    - intros (b & H & ->). exists (flag b),false. split; last done.
      exists (Returned (flag b)). split; first done. apply truth_exact. by exists (Returned b).
  Qed.

  Definition observe x i w b after :=
    exists y ready mid, read x w (Z.of_nat i) (Returned y) ready /\
      truth sm y ready (Returned b) mid /\ release ops y None mid after.

  Lemma observe_ok rest tail t i w ps after :
    more ops 1 rest field tail t i w ps ok after <->
    exists b next suffix, observe t i w b next /\ tail t (S i) next suffix ok after /\
      ps = wrote b :: suffix.
  Proof.
    rewrite more_ok. split.
    - intros (y & ready & prefix & mid & released & suffix & Hr & Hfirst & Hrel & Hrest & ->).
      apply truth_ok in Hfirst as (b & Ht & ->). exists b,released,suffix.
      split; last done. by exists y,ready,mid.
    - intros (b & next & suffix & (y & ready & mid & Hr & Ht & Hrel) & Htail & ->).
      exists y,ready,[wrote b],mid,next,suffix. split; first done.
      split; last done. apply truth_ok. by exists b.
  Qed.

  Definition both (l r : bool) : result :=
    Answer [Stored (flag l);Stored (flag r)] ok.

  Theorem pair_ok x w r after :
    parsed (pair Predicate Predicate) x w r after /\ outcome r = ok <->
    exists l b ready next,
      inspect ops 2 x w ok ready /\ observe x 0 ready l next /\
      observe x 1 next b after /\ r = both l b.
  Proof.
    rewrite parse_ok. split.
    - intros (ps & H & ->). apply gate_ok in H as (ready & Hlen & H).
      apply observe_ok in H as (l & next & tail & Hl & H & ->).
      apply observe_ok in H as (b & last & suffix & Hb & (-> & _ & ->) & ->).
      by exists l,b,ready,next.
    - intros (l & b & ready & next & Hlen & Hl & Hb & ->).
      exists [wrote l;wrote b]. split; last done.
      apply gate_ok. exists ready. split; first done.
      apply observe_ok. exists l,next,[wrote b]. split; first done. split; last done.
      apply observe_ok. by exists b,after,[].
  Qed.

  (* The child's lookup is in the world after releasing the first
     temporary. The child itself survives the entire inner conversion. *)
  Definition observe_child x w b after :=
    exists child opened ready mid, read x w 1%Z (Returned child) opened /\
      inspect ops 1 child opened ok ready /\ observe child 0 ready b mid /\
      release ops child None mid after.

  Theorem nested_ok x w r after :
    parsed (nested Predicate Predicate) x w r after /\ outcome r = ok <->
    exists l b ready next,
      inspect ops 2 x w ok ready /\ observe x 0 ready l next /\
      observe_child x next b after /\ r = both l b.
  Proof.
    rewrite parse_ok. split.
    - intros (ps & H & ->). apply gate_ok in H as (ready & Hlen & H).
      apply observe_ok in H as (l & next & tail & Hl & H & ->).
      apply more_ok in H as (child & opened & prefix & mid & last & suffix & Hr &
        Hchild & Hrel & (-> & _ & ->) & ->).
      apply gate_ok in Hchild as (inside & Hcount & H).
      apply observe_ok in H as (b & finish & rest & Hb & (-> & _ & ->) & ->).
      exists l,b,ready,next. split; first done. split; first done. split; last done.
      by exists child,opened,inside,finish.
    - intros (l & b & ready & next & Hlen & Hl &
        (child & opened & inside & mid & Hr & Hcount & Hb & Hrel) & ->).
      exists [wrote l;wrote b]. split; last done.
      apply gate_ok. exists ready. split; first done.
      apply observe_ok. exists l,next,[wrote b]. split; first done. split; last done.
      apply more_ok. exists child,opened,[wrote b],mid,after,[].
      split; first done. split; last done.
      apply gate_ok. exists inside. split; first done. apply observe_ok. by exists b,mid,[].
  Qed.
End Truth.
