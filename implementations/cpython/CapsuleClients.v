From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Memory Indexed Construction SequenceStorage
  Result OccupiedTuple.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Indexed Array Reference Memory.
From SnakeEyes.CPython Require Import Increment Immortal SequenceCheck ReservePool ListRows ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleSetFrame TupleSet TupleFill TuplePublish
  DropContinuation TupleReentry TupleDisplace IndexError IndexReadApi TupleObserver
  GCLinks GCTrackFrame GCTrack GCDeleteFrame GCDeleteCount CapsuleCheck CapsuleObserve
  CapsuleStorage CapsuleDrop LeafCounts LeafRetirement LastReference TupleLast CapsuleTuple.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Client.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation rows := (list_rows token γ η ptr).
  Local Notation zero := (dying γ η ptr outside resident reserve rows).
  Local Notation installed := (installed_row γ η ptr effects).
  Local Notation stage := (OccupiedTuple.complete effects).
  Implicit Types (w mid : sequence_world Id) (x old y k : Id) (xs ys : list Id) (flags : Z).
  Variable o : tuple_observer.
  Local Notation last := (last_reference γ η ptr outside resident reserve rows).
  Local Notation building := (private_tuple γ ptr outside effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation model := (storage_construction effects).
  Local Notation state := (observer_state token γ ptr o).
  Local Notation result := (capsule_observation γ ptr o).

  (* Both client functions and the callback dispatch execute. The only
     remaining allocator call here is the final object-domain free. *)
  Theorem wp_client_tuple_observation client e api dealloc w x xs old y flags k
      cell t interp links gcflags n :
    at_index xs 0 = Some old -> feature flags (1 ≪ 26) = true -> new_tuple_at effects w x ->
    feature gcflags 16384 = true -> ~ resident old -> payloads w !! old = None ->
    let ys := replace_at xs 0 y in
    let mid := stage w x ys in
    let after := remove_leaf old mid in
    on_item_release effects old mid after ->
    fntbl_entry client (impl_client_tuple_fill api) -∗
    tuple_set_entries e api -∗ xdecref_entries (ts_xdec e) dealloc -∗
    type_flags (ptr cls) flags -∗ building x (Some <$> xs) -∗ root γ y -∗ last old w None -∗
    observer_entries token o dealloc -∗ state k old x cell t interp links gcflags n -∗
    WP call_three client (ptr x) (i2v 0 ssize_t) (ptr y) {{ v,
      ⌜v = i2v 0 i32 ∧ old ∉ ys ∧
         Construction.fill model TuplePayload x (Some <$> xs) 0 y (stage w x xs)
           (Some <$> ys) (Returned tt) after⌝ ∗
      installed x ys flags ∗ runtime after None ∗
      result k old y cell t interp links gcflags n }}.
  Proof.
    iIntros (Hhit Hflag Hfresh Hgc Haway Habs ys mid after Hrelease)
      "Hfn Hapi Hdec Hflags Hb Hy Hw Hentries Hobs".
    iAssert (⌜x ≠ old⌝)%I as %Hne.
    { iDestruct "Hw" as (roots pool) "(_ & _ & _ & (_ & Hstore & _) & _)".
      iDestruct "Hobs" as "(_ & Hfact & _)".
      iDestruct (object_lookup with "Hstore Hfact") as %Hold.
      iPureIntro. intros Heq. rewrite /object_at -Heq (proj1 Hfresh) in Hold. done. }
    iApply (wp_client_displace_last token γ η ptr outside resident reserve effects
      client e api dealloc w x xs (i2v 0 ssize_t) 0 old y flags after _ eq_refl Hhit Hflag Hfresh Hrelease
      with "Hfn Hapi Hdec Hflags Hb Hy Hw").
    iIntros (_) "Hrow Hzero".
    iApply (wp_observer_drop token γ η ptr outside resident reserve effects o
      dealloc k old mid x ys y flags cell t interp links gcflags n
      (replacement_visible _ _ _ _ Hhit) Hflag Hgc Haway with "Hentries Hobs Hrow Hzero").
    by rewrite /mid /OccupiedTuple.complete /put_payload /= lookup_insert_ne.
  Qed.
End Client.
