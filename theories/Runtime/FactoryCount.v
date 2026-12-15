From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Collections SetStorage
  SetRemoval LinearSet SetCount SetFactory.

Section Fresh.
  Context `{Countable Id}.
  Variable classes : set_classes Id.
  Variable target : Id.
  Variable maximum : Z.
  Implicit Types (w : set_world Id) (frozen : bool).

  Lemma allocated_empty w frozen :
    members (table (allocate classes target w frozen) target) = [].
  Proof.
    have Hview := classified_elements _ _ _ _ (allocated_class classes target w frozen).
    by rewrite allocated_elements in Hview; injection Hview.
  Qed.

  Lemma allocated_count w frozen :
    (0 <= maximum)%Z ->
    exists n, count maximum (allocate classes target w frozen) target = Some n /\
      length_Z n = 0%Z.
  Proof.
    intros Hmax. have Hcard : cardinal (allocate classes target w frozen) target = 0%Z.
    { by rewrite /cardinal allocated_empty. }
    have Hreg : registered (allocate classes target w frozen) target.
    { exists (header classes frozen,fresh_set). apply updated_set. }
    destruct (count_complete maximum _ _ Hreg ltac:(by rewrite Hcard))
      as (n & Hcount & Hn). exists n. by rewrite Hn.
  Qed.
End Fresh.
