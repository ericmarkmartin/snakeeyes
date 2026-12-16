From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReferenceWrappers ReleaseCode GCTrackFrame
  NoMemoryGuard ReserveState ReserveHeap TupleReserve ObjectRelease
  ByteArrayNewFrame ByteArrayNewHeader ByteArrayNewRelease ByteArrayNewReserve
  ByteArrayCopyLoan.

Section Release.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).

  Definition array_drop_code e api :=
    (∃ xdec, fntbl_entry api (impl_Py_DecRef xdec) ∗
      fntbl_entry xdec (impl_Py_XDECREF (an_dec e)))%I.

  (* A finalizer can run while handling a failed second allocation.
     This built-in object has no user callback. Its deallocator keeps
     the pending exception cell and active reserve object untouched. *)
  Theorem wp_drop_copied_pending e r d api p bs w err :
    array_rt e = reserve_runtime pool ->
    array_drop_code e api -∗ array_release_services token (an_dec e) (array_rt e) r d -∗
    array_inventory e r -∗ heap w err -∗
    array_owned token e p -∗ copied_array token p bs -∗
    WP call_ptr api p {{ _, array_inventory e r ∗ heap w err }}.
  Proof.
    iIntros (Hrt) "(%xdec & Hapi & Hxdec) Hrelease (Hsize & Htype & Hslots) Hw Howner Hrow".
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Howner" as "(_ & _ & [#Hbound _] & _)".
      iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
    have Hnz : p ≠ NULL_loc by intros ->.
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hapi").
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc p) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    rewrite decide_False; last done.
    iDestruct (lend_tracer_pending with "Hw") as "[Htrace Hclose]".
    iEval (rewrite -Hrt) in "Htrace Hclose".
    iPoseProof (wp_release_new_array with "Hrelease [$Htrace $Hslots] Howner Hrow")
      as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (u) "[Htrace Hslots]".
    iFrame "Hsize Htype Hslots". by iApply "Hclose".
  Qed.
  Corollary wp_drop_copied e r d api p bs w :
    array_rt e = reserve_runtime pool ->
    array_drop_code e api -∗ array_release_services token (an_dec e) (array_rt e) r d -∗
    array_inventory e r -∗ heap w None -∗
    array_owned token e p -∗ copied_array token p bs -∗
    WP call_ptr api p {{ _, array_inventory e r ∗ heap w None }}.
  Proof. apply wp_drop_copied_pending. Qed.
End Release.
