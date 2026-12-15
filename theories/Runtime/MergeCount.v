From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage HashProbe SetAdd SetRemoval SetStorage SetPrefix LinearSet SetFactory.
From SnakeEyes.Runtime Require Import DictWalk CachedSet.
From SnakeEyes.Runtime Require Import Collections SetFamily CachedSource.
From SnakeEyes.Runtime Require Import Length ContainerSize TemporarySize SetCount MergeSet.

Section Measure.
  Context `{Countable Id}.
  Variable view : cache_view Id.
  Variable classes : set_classes Id.
  Variable target memory_error : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Local Notation empty := (factory classes target memory_error base).
  Local Notation created w frozen := (allocate classes target w frozen).
  Implicit Types (w : state) (src : Id) (xs : cache Id) (frozen : bool).

  Local Notation result w frozen xs := (copied classes target w frozen xs).
  Local Notation size xs := (Z.of_nat (length xs)).
  Local Notation model := (merge_factory view classes target memory_error base).
  Variable maximum : Z.
  Variable release : Id -> option Id -> state -> state -> Prop.

  Lemma copied_used w frozen xs : ~ fresh target (result w frozen xs).
  Proof. by rewrite /fresh /heap /copied /install /= lookup_insert_eq. Qed.

  Lemma copied_size w frozen xs :
    cardinal (result w frozen xs) target = size xs.
  Proof.
    rewrite /cardinal copied_table -saved_keys length_fmap.
    by change (Z.of_nat (length (saved (buckets (unpack xs)))) = size xs); rewrite unpack_saved.
  Qed.

  Lemma set_cardinality w frozen src h p :
    sets w !! src = Some (h,p) ->
    cardinal (result w frozen (saved (buckets p))) target = cardinal w src.
  Proof.
    intros Hsrc. rewrite copied_size /cardinal /table (known_current _ _ _ _ Hsrc).
    by rewrite -saved_keys length_fmap.
  Qed.

  Lemma dict_cardinality w frozen src cells saved_in :
    cardinal (result w frozen (annotated saved_in src cells)) target =
    Z.of_nat (length (live_entries cells)).
  Proof. by rewrite copied_size /annotated length_fmap. Qed.

  Lemma copied_count w frozen xs :
    (size xs <= maximum)%Z ->
    exists n, count maximum (result w frozen xs) target = Some n /\ length_Z n = size xs.
  Proof.
    intros Hbound.
    have Hreg : registered (result w frozen xs) target by eexists; apply copied_at.
    have Hmax : (cardinal (result w frozen xs) target <= maximum)%Z by rewrite copied_size.
    destruct (count_complete maximum _ _ Hreg Hmax) as (n & Hcount & Hn).
    exists n. by rewrite Hn copied_size.
  Qed.

  Lemma measure_copy w frozen src xs after :
    read view w src = Some xs -> (size xs <= maximum)%Z -> prepared classes target w ->
    (forall last, release target None (result w frozen xs) last <-> last = after) ->
    sized (sizes maximum) SetEntries (set_call model frozen (Some src)) w /\
    exists n, length_Z n = size xs /\
      effect_at (temporary_size (sizes maximum) SetEntries release
        (set_call model frozen (Some src))) w (Returned n) after.
  Proof.
    intros Hread Hbound Hgiven Hrelease.
    destruct (copied_count w frozen xs Hbound) as (n & Hcount & Hn).
    have Hnew := merge_at view classes target memory_error base w frozen src xs Hread Hgiven.
    have [Hview Hrun] := measured_at (sizes maximum) SetEntries release
      (set_call model frozen (Some src)) w target _ n after Hnew Hcount Hrelease.
    split; first done. by exists n.
  Qed.
End Measure.
