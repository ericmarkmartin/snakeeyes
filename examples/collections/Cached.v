From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Collections Mutation
  SetStorage SetFactory SetMembership CachedSet CachedSource CachedLookup CachedMembership
  HashReentry MergeSet LinearSet.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference Status Collections Mutation
  TemporaryKey.
From SnakeEyes.Examples.Collections Require Import Code Proof SetMembership.

Section Cached.
  Context `{!refinedcG Σ, Countable Id} {maximum : Z}.
  Local Notation state := (set_world Id).
  Variable view : cache_view Id.
  Variable classes : set_classes Id.
  Variables target exc negative : Id.
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable source owned receiver : loc -> Id -> iProp Σ.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation model := (merge_factory view classes target exc base).
  Local Notation argument := (live_argument source).
  Local Notation hash := (hash_value maximum).
  Local Notation mid w frozen xs := (copied classes target w frozen xs).

  (* A reentrant hash may have changed the copied table. Membership
     uses the post-hash contents before the final release. *)
  Lemma wp_query_cache (compute : Id -> effect state hash Id)
      frozen client make check drop p q src key w xs h changed after :
    read view w src = Some xs ->
    prepared classes target w ->
    effect_at (compute key) (mid w frozen xs) (Returned h) changed ->
    ready changed target ->
    (forall final, release target None changed final <-> final = after) ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    set_new_spec model runtime source owned frozen make -∗
    key_spec runtime receiver (tables compute negative) (ContainsKey SetTable) check -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    argument p (Some src) -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v i32 = Some (bool_code (hit (saved (table changed target)) key h))⌝ ∗
      argument p (Some src) ∗ receiver q key ∗ runtime after None }}.
  Proof.
    intros Hread Hgiven Hhash Hready Hrelease.
    destruct (after_hash view classes target exc base compute negative release
      w frozen src xs key h changed after Hread Hgiven Hhash Hready Hrelease) as [Hok Hexact].
    exact (wp_checked model runtime source owned receiver release (tables compute negative)
      frozen client make check drop p q (Some src) key w
      (Returned (hit (saved (table changed target)) key h)) after Hok Hexact).
  Qed.

  (* A concrete reentrant hash can clear the mutable copy, return an
     updated hash, or raise the key itself. The pending error remains
     observable through the drop. *)
  Variable mutate : bool.
  Variable current : Id -> option hash.
  Local Notation compute := (callback classes target mutate current).
  Local Notation result frozen xs key := (observed mutate current frozen xs key).

  Lemma wp_hash_reentry frozen client make check drop p q src key w xs after :
    read view w src = Some xs ->
    prepared classes target w ->
    (forall final, release target (pending (result frozen xs key))
      (modified classes target mutate (mid w frozen xs) key) final <-> final = after) ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    set_new_spec model runtime source owned frozen make -∗
    key_spec runtime receiver (tables compute negative) (ContainsKey SetTable) check -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    argument p (Some src) -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v i32 = Some (encode_result bool_code (-1) (result frozen xs key)).1⌝ ∗
      argument p (Some src) ∗ receiver q key ∗ runtime after (pending (result frozen xs key)) }}.
  Proof.
    intros Hread Hgiven Hrelease.
    destruct (check_copy classes target mutate current view exc negative base release
      w frozen src xs key after Hread Hgiven Hrelease) as [Hok Hexact].
    exact (wp_checked model runtime source owned receiver release (tables compute negative)
      frozen client make check drop p q (Some src) key w (result frozen xs key) after Hok Hexact).
  Qed.
End Cached.
