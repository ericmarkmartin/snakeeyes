From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage HashProbe SetAdd SetRemoval SetStorage SetPrefix LinearSet SetFactory.
From SnakeEyes.Runtime Require Import DictWalk CachedSet.
From SnakeEyes.Runtime Require Import Collections SetFamily CachedSource.
From SnakeEyes.Runtime Require Import Calls Mutation ProbeOrder IdentityTable TableLookup
  MergeSet LinearRemoval.
From SnakeEyes.Runtime Require Import TemporaryKey SetMembership CachedLookup.

Section Membership.
  Context `{Countable Id} {maximum : Z}.
  Variable view : cache_view Id.
  Variable classes : set_classes Id.
  Variable target memory_error : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Local Notation empty := (factory classes target memory_error base).
  Local Notation created w frozen := (allocate classes target w frozen).
  Implicit Types (w : state) (src : Id) (xs : cache Id) (frozen : bool).

  Local Notation hash := (hash_value maximum).
  Variable compute : Id -> effect state hash Id.
  Variable negative : Id.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation collections := (merge_factory view classes target memory_error base).
  Local Notation model := (tables compute negative).
  Local Notation copied_to w frozen xs := (copied classes target w frozen xs).
  Local Notation action := (ContainsKey SetTable).
  Local Notation check frozen src key :=
    (membership collections model release frozen (Some src) key).
  Implicit Types (key : Id) (h : hash) (mid after : state).

  (* The hash callback runs after publication. The probe reads the
     table that exists on return from that callback. *)
  Lemma after_hash w frozen src xs key h mid after :
    read view w src = Some xs -> prepared classes target w ->
    effect_at (compute key) (copied_to w frozen xs) (Returned h) mid ->
    ready mid target ->
    (forall last, release target None mid last <-> last = after) ->
    callable collections model frozen (Some src) key w /\
    effect_at (check frozen src key) w
      (Returned (hit (saved (table mid target)) key h)) after.
  Proof.
    intros Hread Hgiven Hhash Hvalid Hrelease.
    have Hmade := merge_at view classes target memory_error base w frozen src xs Hread Hgiven.
    have Hok : SetMembership.allowed model (copied_to w frozen xs) target key.
    { split; [done|apply compact_ready]. }
    exact (checked_at (SetMembership.allowed model) (set_call collections frozen)
      (key_call model action) release _ _ _ _ _ _ _ _ Hmade Hok
      (query_at compute negative _ _ _ _ _ Hhash Hvalid) Hrelease).
  Qed.

  Lemma unchanged w frozen src xs key h after :
    read view w src = Some xs -> prepared classes target w ->
    effect_at (compute key) (copied_to w frozen xs) (Returned h) (copied_to w frozen xs) ->
    (forall last, release target None (copied_to w frozen xs) last <-> last = after) ->
    callable collections model frozen (Some src) key w /\
    effect_at (check frozen src key) w (Returned (hit xs key h)) after.
  Proof.
    intros Hread Hgiven Hhash Hrelease.
    have Hknown := after_hash _ _ _ _ _ _ _ _ Hread Hgiven Hhash
      (compact_ready _ _ _ _ _) Hrelease.
    by rewrite copied_hashes in Hknown.
  Qed.

  Lemma hash_error w frozen src xs key e mid after :
    read view w src = Some xs -> prepared classes target w ->
    effect_at (compute key) (copied_to w frozen xs) (Raised e) mid ->
    (forall last, release target (Some e) mid last <-> last = after) ->
    callable collections model frozen (Some src) key w /\
    effect_at (check frozen src key) w (Raised e) after.
  Proof.
    intros Hread Hgiven Hhash Hrelease.
    have Hmade := merge_at view classes target memory_error base w frozen src xs Hread Hgiven.
    have Hok : SetMembership.allowed model (copied_to w frozen xs) target key.
    { split; [done|apply compact_ready]. }
    exact (checked_at (SetMembership.allowed model) (set_call collections frozen)
      (key_call model action) release _ _ _ _ _ _ _ _ Hmade Hok
      (query_error compute negative _ target _ _ _ Hhash) Hrelease).
  Qed.

  Lemma changed_hash xs key h :
    (forall code, (key,code) ∈ xs -> code <> hash_Z h) ->
    hit xs key h = false.
  Proof.
    intros Hchanged. apply bool_decide_eq_false. intros Hmember.
    exact (Hchanged _ Hmember eq_refl).
  Qed.
End Membership.
