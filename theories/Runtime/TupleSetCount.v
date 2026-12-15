From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage SetRemoval SetStorage SetPrefix LinearSet LinearAdd SetFactory SetFamily FactoryCount.
From SnakeEyes.Runtime Require Import Collections TupleSnapshot SetFold.
From SnakeEyes.Runtime Require Import Length ContainerSize TemporarySize SetCount TupleSet.

Section Count.
  Context `{Countable Id} {limit : Z}.
  Variable common : hash_value limit.
  Variable classes : set_classes Id.
  Variable target memory_error tuple_class : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Implicit Types (w : state) (src : option Id) (frozen : bool) (xs : list Id).

  Variable maximum : Z.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation size xs := (Z.of_nat (length (remove_dups xs))).
  Local Notation view := (sizes maximum (Id := Id)).
  Local Notation model := (tuple_factory common classes target memory_error tuple_class base).
  Local Notation first frozen src := (set_call model frozen src).

  Lemma tuple_size w frozen xs :
    cardinal (result w frozen xs) target = size xs.
  Proof. by rewrite /cardinal (built_keys common target classes w frozen xs). Qed.

  Lemma tuple_count w frozen xs :
    (Z.of_nat (length xs) <= maximum)%Z ->
    exists n, count maximum (result w frozen xs) target = Some n /\ length_Z n = size xs.
  Proof.
    intros Hbound. have [[_ [Hreg _]] _] := built_class common target classes w frozen xs.
    have Hlen : (cardinal (result w frozen xs) target <= maximum)%Z.
    { rewrite tuple_size. eapply Z.le_trans; last exact Hbound.
      apply Nat2Z.inj_le. exact (unique_bound xs). }
    destruct (count_complete maximum _ _ Hreg Hlen) as (n & Hcount & Hn).
    exists n. by rewrite Hn tuple_size.
  Qed.

  Lemma tuple_measure w frozen src xs after :
    source_items tuple_class (heap w) src = Some xs ->
    (Z.of_nat (length xs) <= maximum)%Z ->
    prepared classes target w ->
    (forall last, release target None (result w frozen xs) last <-> last = after) ->
    sized view SetEntries (first frozen src) w /\
    exists n, length_Z n = size xs /\
      effect_at (temporary_size view SetEntries release (first frozen src)) w (Returned n) after.
  Proof.
    intros Hread Hbound Hgiven Hrelease.
    destruct (tuple_count w frozen xs Hbound) as (n & Hcount & Hn).
    have Hmake := direct_at common classes target memory_error tuple_class base
      w frozen src xs Hread Hgiven.
    have [Hview Hrun] := measured_at view SetEntries release (first frozen src) w target _ n after
      Hmake Hcount Hrelease.
    split; first done. by exists n.
  Qed.
End Count.
