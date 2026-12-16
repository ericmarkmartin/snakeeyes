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
  CapsuleStorage CapsuleDrop LeafCounts LeafRetirement.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Runtime services and concrete addresses used by the generated observer. *)
Record tuple_observer := TupleObserver {
  obs_drop : capsule_drop;
  obs_callback : addr;
  obs_ctx : loc;
  obs_ptr : loc;
  obs_get : loc;
  obs_index : index_symbols
}.

Section Tuple.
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
  Local Notation d := (obs_drop o).
  Local Notation e := (cap_service d).
  Local Notation cb := (obs_callback o).

  Definition observer_functions dealloc : iProp Σ :=
    (capsule_drop_entries d dealloc ∗
      fntbl_entry (fn_loc cb) (impl_client_tuple_observer (obs_ctx o) (obs_ptr o) (obs_get o)) ∗
      observation_entries e (obs_ctx o) (obs_ptr o) ∗
      read_entries TupleBorrow (obs_index o) (obs_get o))%I.

  Definition observer_entries dealloc : iProp Σ :=
    (observer_functions dealloc ∗ free_api token ObjectDomain (object_free (cap_delete d)))%I.

  Definition observer_state k old x cell t interp links flags n : iProp Σ :=
    (⌜cap_base e = ptr k⌝ ∗ object_fact γ old 1 (leaf_record k) ∗
      low_count (ptr k) (max_int u32) ∗ capsule_context d t interp flags n ∗
      capsule_storage token (ptr old) flags ∗ capsule_links links (ptr old) ∗
      observation_data OwnCapsule e (ptr old) (ptr x) cell ∗
      cap_word OwnCapsule (ptr old) "destructor" (fn_loc cb) ∗ cell ↦|void*|)%I.

  Definition capsule_observation k old y cell t interp links flags n : iProp Σ :=
    (observed ptr cell y ∗ retired γ old ∗ low_count (ptr k) (max_int u32) ∗
      capsule_context d t interp flags (after_delete n) ∗ unlinked links ∗
      alloc_alive_loc (ptr k))%I.

  Theorem wp_observer_drop dealloc k old mid x ys y flags cell t interp links gcflags n :
    at_index ys 0 = Some y -> feature flags (1 ≪ 26) = true -> feature gcflags 16384 = true ->
    ~ resident old -> payloads mid !! old = None ->
    observer_entries dealloc -∗ observer_state k old x cell t interp links gcflags n -∗
    installed x ys flags -∗ zero old mid None -∗
    WP call_ptr dealloc (ptr old) {{ _,
      installed x ys flags ∗ runtime (remove_leaf old mid) None ∗
      capsule_observation k old y cell t interp links gcflags n }}.
  Proof.
    iIntros (Hhit Hflag Hgc Haway Habs)
      "[(Hdrop & Hclient & Hentries & Hget) Hfree]
       (%Hk & Hfact & Hsat & Hctx & Hstore & Hlinks & Hdata & Hcb & Hcell) Hrow Hzero".
    iPoseProof (wp_drop_capsule token d dealloc t interp gcflags n links (ptr old)
      cb (ptr x) cell (installed x ys flags ∗ runtime (remove_leaf old mid) None ∗
        observed ptr cell y ∗ retired γ old ∗ low_count (ptr k) (max_int u32))%I Hgc with
      "Hdrop Hfree Hctx Hstore Hlinks Hdata Hcb [Hclient Hentries Hget Hcell Hrow Hzero Hfact Hsat]") as "H".
    { iIntros "Hdata".
      iPoseProof (wp_observation_data with "Hentries Hdata") as "Hread".
      iPoseProof (wp_observe token γ η ptr outside resident reserve effects
        (fn_loc cb) (obs_ctx o) (obs_ptr o) (obs_index o) (obs_get o)
        cell old mid x ys y flags _ Hhit Hflag with "Hclient Hcell Hread Hget Hrow Hzero") as "H".
      iApply wp_fupd. iApply (wp_wand with "H").
      iIntros (v) "(Hresult & Hdata & Hrow & Hzero)".
      iMod (retire_leaf _ _ _ _ _ _ _ _ _ _ _ Haway Habs with "Hzero Hfact Hsat")
        as "(Hw & Hret & Hsat & Hcount)".
      iModIntro. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(Hctx & Htail & Halive & Hrow & Hw & Hresult & Hret & Hsat)".
    iEval (rewrite Hk) in "Halive". by iFrame.
  Qed.
End Tuple.
