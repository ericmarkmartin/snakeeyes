From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage HashProbe SetAdd SetRemoval SetStorage SetPrefix LinearSet SetFactory.
From SnakeEyes.Runtime Require Import DictWalk CachedSet.
From SnakeEyes.Runtime Require Import Collections SetFamily CachedSource.
From SnakeEyes.Runtime Require Import Calls Mutation ProbeOrder IdentityTable TableLookup
  MergeSet LinearRemoval.
From SnakeEyes.Runtime Require Import TemporaryKey SetMembership CachedLookup.
From SnakeEyes.Runtime Require Import CachedMembership.

(* The query's hash implementation can reenter a mutable copy through
   an alias. The modeled callback optionally clears such a set when
   this very key occurs in it, then returns its current hash or raises
   the key itself. An exception-valued key supports this latter case. *)
Section Reentry.
  Context `{Countable Id}.
  Local Notation state := (set_world Id).
  Variable classes : set_classes Id.
  Variable target : Id.
  Variable mutate : bool.
  Implicit Types (w : state) (key x : Id) (xs : cache Id) (frozen : bool).

  Definition alias w key :=
    if mutate then match elements classes false w target with
    | Some keys => bool_decide (key ∈ keys)
    | None => false
    end else false.

  Definition modified w key := if alias w key then cleared w target else w.

  Lemma alias_registered w key : alias w key = true -> registered w target.
  Proof.
    rewrite /alias /elements. destruct mutate; last discriminate.
    destruct (sets w !! target) as [[h p]|] eqn:Hrow; last discriminate. by exists (h,p).
  Qed.

  Lemma alias_copy w frozen xs key :
    alias (copied classes target w frozen xs) key =
      (mutate && negb frozen && bool_decide (key ∈ (fst <$> xs)))%bool.
  Proof.
    rewrite /alias /elements copied_at. destruct mutate; last done.
    destruct frozen.
    - have Hne : sequence_class (header classes true) <> class_for classes false.
      { intros He. apply (classes_differ classes). by symmetry. }
      by rewrite (bool_decide_false _ Hne).
    - rewrite bool_decide_true; first done. by rewrite unpack_values.
  Qed.

  Lemma cleared_other w x :
    target <> x -> sets (cleared w target) !! x = sets w !! x.
  Proof.
    intros Hne. rewrite /cleared /overwrite /write.
    destruct (sets w !! target) as [[header p]|]; last done. by rewrite /= lookup_insert_ne.
  Qed.

  Lemma modified_ready w x key : ready w x -> ready (modified w key) x.
  Proof.
    intros Hready. unfold modified. destruct (alias w key) eqn:Halias; last done.
    destruct (decide (target = x)) as [<-|Hne].
    - apply empty_ready. exact (proj1 Hready).
    - by rewrite /ready /registered /table /current /stored_set (cleared_other _ _ Hne).
  Qed.

  Context {maximum : Z}.
  Local Notation hash := (hash_value maximum).
  Variable current : Id -> option hash.
  Definition answer key : api_result hash Id :=
    match current key with Some h => Returned h | None => Raised key end.
  Definition callback key : effect state hash Id :=
    λ w out after, out = answer key /\ after = modified w key.

  Lemma callback_safe w x key h mid :
    ready w x -> callback key w (Returned h) mid -> ready mid x.
  Proof. intros Hready [_ ->]. by apply modified_ready. Qed.

  Definition observed frozen xs key : api_result bool Id :=
    match current key with
    | None => Raised key
    | Some h =>
        if (mutate && negb frozen && bool_decide (key ∈ (fst <$> xs)))%bool
        then Returned false else Returned (hit xs key h)
    end.

  Variable view : cache_view Id.
  Variable exc negative : Id.
  Variable base : collection_model state Id Id.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation collections := (merge_factory view classes target exc base).
  Local Notation model := (tables callback negative).
  Local Notation built w frozen xs := (copied classes target w frozen xs).
  Local Notation result w frozen xs key := (modified (built w frozen xs) key).

  Lemma check_copy w frozen src xs key after :
    read view w src = Some xs -> prepared classes target w ->
    (forall last, release target (pending (observed frozen xs key))
      (result w frozen xs key) last <-> last = after) ->
    callable collections model frozen (Some src) key w /\
    effect_at (membership collections model release frozen (Some src) key) w
      (observed frozen xs key) after.
  Proof.
    intros Hread Hgiven Hrelease.
    have Hcallback : effect_at (callback key) (built w frozen xs)
      (answer key) (result w frozen xs key) by intros.
    rewrite /observed in Hrelease *. rewrite /answer in Hcallback.
    destruct (current key) as [h|] eqn:Hvalue.
    - have Hinitial := compact_ready classes target w frozen xs.
      have Hready := modified_ready _ _ key Hinitial.
      rewrite -(alias_copy w frozen xs key) in Hrelease *.
      destruct (alias (built w frozen xs) key) eqn:Ha.
      + have Hknown := after_hash view classes target exc base callback negative release
          w frozen src xs key h _ after Hread Hgiven Hcallback Hready Hrelease.
        rewrite /modified Ha /table /cleared /overwrite (written _ _ _ (proj1 Hinitial)) in Hknown.
        exact Hknown.
      + rewrite /modified Ha in Hcallback Hrelease.
        exact (unchanged view classes target exc base callback negative release
          w frozen src xs key h after Hread Hgiven Hcallback Hrelease).
    - exact (hash_error view classes target exc base callback negative release
        w frozen src xs key key _ after Hread Hgiven Hcallback Hrelease).
  Qed.
End Reentry.
