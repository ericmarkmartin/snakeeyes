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
  CapsuleStorage CapsuleDrop LeafCounts LeafRetirement LastReference TupleLast CapsuleTuple
  CapsuleClients CapsuleInstall ReferenceCode LastRetain TupleConstructionClients.
From SnakeEyes.Examples.Construction Require Import Code Setup.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record observer_setup := ObserverSetup {
  setup_context : loc;
  setup_destructor : loc;
  setup_retain : loc;
  setup_fill : loc;
  setup_assignment : tuple_assignment;
  setup_set : loc;
  setup_dealloc : loc
}.

Section Install.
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

  Variable s : observer_setup.
  Local Notation service := (cap_service (obs_drop o)).
  Local Notation observer := (fn_loc (obs_callback o)).
  Local Notation fill := (setup_fill s).
  Local Notation e := (setup_assignment s).

  Definition setup_functions : iProp Σ :=
    (capsule_setters service (setup_context s) (setup_destructor s) ∗
     fntbl_entry fill (impl_client_tuple_fill (setup_set s)) ∗ tuple_set_entries e (setup_set s) ∗
     xdecref_entries (ts_xdec e) (setup_dealloc s) ∗
     (∃ helper inc, fntbl_entry (setup_retain s) (ReferenceCode.impl_Py_NewRef helper) ∗
       fntbl_entry helper (ReferenceCode.impl__Py_NewRef inc) ∗ fntbl_entry inc ReferenceCode.impl_Py_INCREF) ∗
     observer_functions o (setup_dealloc s))%I.

  Definition setup_entries : iProp Σ :=
    (setup_functions ∗ free_api token ObjectDomain (object_free (cap_delete (obs_drop o))))%I.

  Definition unarmed_state k old x cell t interp flags n :=
    (⌜cap_base service = ptr k⌝ ∗ object_fact γ old 1 (leaf_record k) ∗
      low_count (ptr k) (max_int u32) ∗ capsule_context (obs_drop o) t interp flags n ∗
      capsule_storage token (ptr old) flags ∗ gc_fresh (ptr old) ∗
      observation_data OwnCapsule service (ptr old) (ptr x) NULL_loc ∗
      cap_word OwnCapsule (ptr old) "destructor" NULL_loc ∗ cell ↦|void*|)%I.

  Definition replacement_result w x old y flags k cell t interp gcflags n v :=
    let after := remove_leaf old (stage w x [y]) in
    (⌜v = i2v 0 i32 ∧ old ∉ [y] ∧
        Construction.fill model TuplePayload x [Some old] 0 y (stage w x [old])
          [Some y] (Returned tt) after⌝ ∗
     installed x [y] flags ∗ runtime after None ∗ result k old y cell t interp None gcflags n)%I.

  (* The two calls use the same wrapper and CPython setter. Only
     the second store can cause reentry. The sole root moves into
     the slot before the first use of the capsule as a borrow. *)
  Theorem wp_observer_install w x old y flags k cell t interp gcflags n (Φ : val -> iProp Σ) :
    feature flags (1 ≪ 26) = true -> new_tuple_at effects w x ->
    feature gcflags 16384 = true -> ~ resident old -> payloads w !! old = None ->
    old ≠ y -> live (sequence_heap w) y ->
    let mid := stage w x [y] in
    on_item_release effects old mid (remove_leaf old mid) ->
    setup_entries -∗ type_flags (ptr cls) flags -∗ building x [None] -∗
    root γ old -∗ last old w None -∗ unarmed_state k old x cell t interp gcflags n -∗
    (∀ v, replacement_result w x old y flags k cell t interp gcflags n v -∗ Φ v) -∗
    observe_install (setup_context s) (setup_destructor s) (setup_retain s) fill
      observer (ptr x) (ptr y) cell (ptr old) Φ.
  Proof.
    iIntros (Hflag Hfresh Hgc Haway Habs Hne Hy mid Hrelease)
      "[(Hsetters & #Hfn & #Hapi & #Hdec & Hnew & Hobs) Hfree] Hflags Hb Hroot Hw
       (%Hk & Hfact & Hsat & Hctrl & Hstore & Hlinks & Hdata & Hcb & Hcell) Hdone".
    iApply (wp_install_setters service _ _ _ _ _ _ _ _ _
      (type_flags (ptr cls) flags ∗ building x [Some old])%I
      with "Hsetters Hdata Hcb [Hflags Hb Hroot]").
    { iApply (wp_client_tuple_fill γ ptr outside effects fill e (setup_set s) x [None]
        (i2v 0 ssize_t) 0 old flags eq_refl eq_refl Hflag with "Hfn [] Hflags Hb Hroot").
      iPoseProof "Hdec" as (dec check) "(Hxdecref & _)".
      iFrame "Hapi". by iExists dec. }
    iIntros "[Hflags Hb] Hdata Hcb".
    iDestruct "Hnew" as (helper inc) "(Hretain & Hhelper & Hinc)".
    iPoseProof (wp_newref_last γ η ptr outside resident reserve rows _ _ _ _ _ _ _ Hne Hy
      with "Hretain Hhelper Hinc Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(-> & Hy & Hw)". iSplit; first done.
    iPoseProof (wp_client_tuple_observation token γ η ptr outside resident reserve effects
      o fill e (setup_set s) (setup_dealloc s) w x [old] old y flags k cell t interp None gcflags n
      eq_refl Hflag Hfresh Hgc Haway Habs Hrelease with
      "Hfn Hapi Hdec Hflags Hb Hy Hw [$Hobs $Hfree] [-Hdone]") as "H".
    { by iFrame. }
    iApply (wp_wand with "H"). iIntros (r) "Hr". by iApply "Hdone".
  Qed.
End Install.
