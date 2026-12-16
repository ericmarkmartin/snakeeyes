From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Memory Indexed Construction SequenceStorage
  Result OccupiedTuple TupleObservation.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Indexed Array Reference Memory.
From SnakeEyes.CPython Require Import Increment Immortal SequenceCheck ReservePool ListRows ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleSetFrame TupleSet TupleFill TuplePublish
  DropContinuation TupleReentry TupleDisplace IndexError IndexReadApi TupleObserver
  GCLinks GCTrackFrame GCTrack GCDeleteFrame GCDeleteCount CapsuleCheck CapsuleObserve
  CapsuleStorage CapsuleDrop LeafCounts LeafRetirement LastReference TupleLast CapsuleTuple
  CapsuleClients CapsuleInstall ReferenceCode LastRetain CapsuleSetup GCType GCHeader CapsuleMemory CapsuleInit CapsuleHeap
  LeafRegistration LeafAddress.
From SnakeEyes.Examples.Construction Require Import Code Setup.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Register.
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
  Local Notation installed := (installed_row γ η ptr effects).
  Local Notation stage := (OccupiedTuple.complete effects).
  Implicit Types (w mid : sequence_world Id) (x old y k : Id) (xs ys : list Id) (flags : Z).
  Variable o : tuple_observer.
  Local Notation building := (private_tuple γ ptr outside effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation result := (capsule_observation γ ptr o).

  Local Notation d := (obs_drop o).
  Local Notation service := (cap_service d).
  Local Notation ty := (cap_base service).
  Local Notation observer := (fn_loc (obs_callback o)).

  Definition permits_retirement w x y k :=
    ∀ old, sequence_heap w !! old = None -> old ≠ x -> outside old = 0%nat ->
      let mid := stage (add_leaf old k w) x [y] in
      on_item_release effects old mid (remove_leaf old mid).

  Definition observer_completed w x y flags k cell t interp gcflags n v : iProp Σ :=
    (∃ old, let allocated := add_leaf old k w in
      let after := remove_leaf old (stage allocated x [y]) in
      ⌜v = i2v 0 i32 ∧ sequence_heap w !! old = None ∧ old ≠ x ∧ old ≠ y ∧
        observed_replacement effects allocated x old y after⌝ ∗
      installed x [y] flags ∗ runtime after None ∗
      result k old y cell t interp None gcflags n)%I.

  (* The two physical count words exclude aliasing with both the
     private receiver and every live object, including the replacement.
     No preselected logical identity for the allocation is required. *)
  Theorem wp_register_observer s w x y flags k cell t interp gcflags n (p : loc)
      (Φ : val -> iProp Σ) :
    address_supply ptr outside w -> p.2 ≠ 0 -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> live (sequence_heap w) y ->
    feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags -> permits_retirement w x y k ->
    setup_entries token o s -∗ type_flags (ptr cls) flags -∗ building x [None] -∗ runtime w None -∗
    alloc_alive_loc ty -∗ low_count ty (max_int u32) -∗ capsule_context d t interp gcflags n -∗
    capsule_fields p (ptr x) NULL_loc NULL_loc -∗ capsule_object token service p -∗
    cell ↦|void*| -∗
    (∀ v, observer_completed w x y flags k cell t interp gcflags n v -∗ Φ v) -∗
    observe_install (setup_context s) (setup_destructor s) (setup_retain s) (setup_fill s)
      observer (ptr x) (ptr y) cell p Φ.
  Proof.
    iIntros (Haddr Hnz Hk Hclass Hnew Hy Hflag Hgc Hrelease)
      "Hcode Hflags Hb Hw Halive Hsat Hctx Hfields (Htype & Hone & Hhi & Hgc & Hticket) Hcell Hdone".
    iAssert (loc_in_bounds ty 0) as "#Hbase".
    { iDestruct "Hsat" as "[#Hbnd _]". iApply (loc_in_bounds_shorten with "Hbnd"). lia. }
    iAssert (loc_in_bounds (ptr x) 0) as "#Hpayload".
    { iDestruct "Hb" as "(_ & #Hbnd & _)". iApply (loc_in_bounds_shorten with "Hbnd"). lia. }
    iAssert (⌜∃ old, ptr old = p ∧ sequence_heap w !! old = None ∧
      outside old = 0%nat ∧ old ≠ x⌝)%I as %(old & <- & Hfresh & Hout & Hne).
    { iDestruct "Hb" as "(_ & _ & Hx & _)".
      by iApply (fresh_leaf with "Hw Hx Hone"). }
    destruct (insert_before_tuple effects w x old k y Hfresh Hne Hnew Hy) as (Htuple & Hlive & Hdiff).
    iDestruct (unarmed_capsule token service _ _ _ Hgc
      with "Halive Hbase Hpayload Htype Hgc Hticket Hfields") as "(Hdata & Hcb & Hstore & Hlinks)".
    iEval (rewrite Hk) in "Hsat".
    iApply fupd_wp.
    iMod (register_leaf token γ η ptr outside resident reserve old k w None Hfresh Hout Hclass
      with "Hw Hsat Hone Hhi") as "(%Hprivate & Hroot & Hfact & Hsat & Hlast)".
    destruct Hprivate as [Haway Habs]. iModIntro.
    iApply (wp_observer_install token γ η ptr outside resident reserve effects o s
      (add_leaf old k w) x old y flags k cell t interp gcflags n Φ Hflag Htuple
      (proj1 Hgc) Haway Habs Hdiff Hlive (Hrelease _ Hfresh Hne Hout)
      with "Hcode Hflags Hb Hroot Hlast [-Hdone]").
    { by iFrame. }
    iIntros (v) "(%Hpost & Hinstalled & Hw & Hresult)".
    iApply "Hdone". iExists old. iFrame.
    iPureIntro. destruct Hpost as (-> & _ & Hstep). do 4 (split; first done).
    apply observe_second_fill; last done.
    exists (leaf_record k). by rewrite /object_at /= lookup_insert_eq.
  Qed.
End Register.
