From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import GCHeader GCReference Increment GCType
  GCTrackFrame NoMemoryGuard ReserveState ReserveHeap InitReserve TupleReserve
  ObjectNewBody ObjectNew ObjectDrop ObjectRelease UnicodeAllocation BytesNewCopy
  ByteArrayNewFrame ByteArrayNewRow ByteArrayNew ByteArrayNewHeader
  ByteArrayNewRelease ByteArrayGrantApi ByteArrayGrantNew ByteArrayUnwind.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  Definition array_inventory e r :=
    (basic_size (an_type e) 56 ∗ low_count (an_type e) (max_int u32) ∗
      object_slots (an_type e) (re_slot r) (re_free r))%I.

  Definition array_reserved e r n data w (v : val) :=
    (array_inventory e r ∗ unicode_space (recovery w)
      (λ p, heap w None ∗ array_owned token e p ∗ array_row token p n data)%I v)%I.

  Lemma reserve_array_error e r n data w :
    recovery_entries env c pool (an_oom e) -∗ array_inventory e r -∗ heap w None -∗
    WP Call (Val (an_oom e)) [] {{ array_reserved e r n data w }}.
  Proof.
    iIntros "Hoom Hclass Hw".
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "[-> Hw]".
    iFrame "Hclass". iLeft. iFrame. by rewrite val_to_of_loc.
  Qed.

  Lemma reserve_array_header e r d n data w :
    array_rt e = reserve_runtime pool ->
    fixed_new_entries (an_object e) (an_new e) -∗
    array_grant_api token (on_malloc (an_object e)) -∗
    array_release_services token (an_dec e) (array_rt e) r d -∗
    recovery_entries env c pool (an_oom e) -∗ array_inventory e r -∗ heap w None -∗
    array_header_request token e n data (array_reserved e r n data w).
  Proof.
    iIntros (Hrt) "Hnew Hmalloc Hrelease Hoom (Hsize & Htype & Hslots) Hw".
    iApply (wp_granted_object with "Hnew Hmalloc Hsize").
    iIntros "Hsize". iSplit.
    - iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (u) "[-> Hw]".
      rewrite /array_header_post decide_True; last done.
      iSplit; first by rewrite val_to_of_loc.
      iFrame "Hsize Htype Hslots". iLeft. iFrame. by rewrite val_to_of_loc.
    - iDestruct (lend_tracer with "Hw") as "[Htrace Hclose]".
      iEval (rewrite -Hrt) in "Htrace Hclose".
      iExists (max_int u32). iFrame "Htype Htrace".
      iIntros (p Hnz) "Hobject Htype Htrace".
      rewrite /array_header_post decide_False; last done.
      iApply (unwind_array with "Hrelease Hobject [$Htrace $Hslots]"). iSplit.
      + iIntros "[Htrace Hslots]".
        iApply (reserve_array_error with "Hoom [$Hsize $Htype $Hslots] (Hclose Htrace)").
      + iIntros "[Htrace Hslots] Howner Hrow".
        iFrame "Hsize Htype Hslots". iRight. iExists p. iSplit; first done.
        iAssert (loc_in_bounds p 0) as "#Hp".
        { iDestruct "Howner" as "(_ & _ & [#Hbounds _] & _)".
          iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
        iSplitR; first by iApply wp_if_precond_alloc.
        iFrame "Howner Hrow". by iApply "Hclose".
  Qed.

  (* An error on any of the three routes consumes the same reserve.
     The partial instance has been freed before recovery runs. *)
  Theorem wp_array_reserved e api r d src q v n data w :
    val_to_Z v i64 = Some (Z.of_nat n) -> array_rt e = reserve_runtime pool ->
    array_constructor token e api data -∗
    fixed_new_entries (an_object e) (an_new e) -∗
    array_grant_api token (on_malloc (an_object e)) -∗
    array_release_services token (an_dec e) (array_rt e) r d -∗
    recovery_entries env c pool (an_oom e) -∗ array_inventory e r -∗ heap w None -∗
    bytes_argument src q n data -∗
    WP call_index api src v {{ array_out src q n data (array_reserved e r n data w) }}.
  Proof.
    iIntros (Hv Hrt) "Hcode Hnew Hmalloc Hrelease Hoom Hclass Hw Harg".
    iApply (wp_array_constructor _ _ _ _ _ _ _ _ _ Hv with "Hcode Harg").
    destruct (bool_decide (Z.of_nat n = max_int i64)).
    - by iApply (reserve_array_error with "Hoom Hclass Hw").
    - by iApply (reserve_array_header with "Hnew Hmalloc Hrelease Hoom Hclass Hw").
  Qed.
End Reserve.
