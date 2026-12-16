From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit TypeInfo.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import MemoryGC MemoryTable MemoryFrame MemoryApi
  GCTrackFrame GCType GCHeader GCReference Increment InitFrame
  NoMemoryGuard ReserveState ReserveHeap InitReserve TupleReserve GenericSize GCNewVarStorage
  ObjectNewBody ObjectNewMemory ObjectNew.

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

  Definition object_services e N tbl :=
    (⌜runtime_global (header_code (on_init e)) = reserve_runtime pool⌝ ∗
      fntbl_entry (on_malloc e) (memory_body (reserve_runtime pool) ObjectDomain MallocOp) ∗
      fixed_allocator N (reserve_runtime pool) ObjectDomain tbl ∗
      malloc_callback (aligned_ticket token) ObjectDomain tbl ∗
      recovery_entries env c pool (report_oom (on_init e)))%I.

  Definition allocated_object h n size refs w (p : loc) :=
    (if decide (p = NULL_loc) then low_count h refs ∗ recovery w else
       new_block_owner token p h n size ∗ low_count h (incremented refs) ∗ heap w None)%I.

  Lemma reserved_object_paths e h i size refs w (P : iProp Σ) :
    runtime_global (header_code (on_init e)) = reserve_runtime pool ->
    recovery_entries env c pool (report_oom (on_init e)) -∗
    low_count h refs -∗ heap w None -∗ P -∗
    new_block_paths token e h i size
      (λ p, P ∗ allocated_object h (item_count i) size refs w p)%I.
  Proof.
    iIntros (Hrt) "Hcode Hrefs Hw HP". iSplit.
    - iPoseProof (wp_PyErr_NoMemory_reserve with "Hcode Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hw]".
      rewrite /allocated_object decide_True; last done. iFrame. by rewrite val_to_of_loc.
    - iDestruct (lend_tracer with "Hw") as "[Htrace Hclose]".
      iExists refs. rewrite Hrt. iFrame "Hrefs Htrace".
      iIntros (p Hnz) "Hobject Hrefs Htrace".
      rewrite /allocated_object decide_False; last done.
      iFrame "HP Hobject Hrefs". by iApply "Hclose".
  Qed.

  Theorem wp_new_fixed_reserved e api h size refs w N tbl :
    16 ≤ size -> size ∈ u64 ->
    fixed_new_entries e api -∗ object_services e N tbl -∗
    basic_size h size -∗ low_count h refs -∗ heap w None -∗
    WP call_ptr api h {{ object_new_post
      (λ p, basic_size h size ∗ allocated_object h None size refs w p)%I }}.
  Proof.
    iIntros (Hmin Hu) "Hcode (%Hrt & Hapi & Htable & Hcb & Hoom) Hsize Hrefs Hw".
    iPoseProof (wp_malloc_api with "Hapi Htable Hcb") as "#Hmalloc".
    iApply (wp__PyObject_New _ _ _ _ _ _ Hmin Hu with "Hcode Hmalloc Hsize").
    iIntros "Hsize". by iApply (reserved_object_paths with "Hoom Hrefs Hw Hsize").
  Qed.

  Theorem wp_new_variable_reserved e api h v n l refs w N tbl :
    val_to_Z v i64 = Some n -> variable_fits l n -> 24 ≤ extent l n ->
    variable_new_entries e api (Some (v,n)) -∗ object_services e N tbl -∗
    instance_extent h l -∗ low_count h refs -∗ heap w None -∗
    WP call_index api h v {{ object_new_post (λ p, instance_extent h l ∗
      allocated_object h (Some n) (padded 8 (extent l n)) refs w p)%I }}.
  Proof.
    iIntros (Hv Hfit Hmin) "Hcode (%Hrt & Hapi & Htable & Hcb & Hoom) Hsize Hrefs Hw".
    iPoseProof (wp_malloc_api with "Hapi Htable Hcb") as "#Hmalloc".
    iApply (wp__PyObject_NewVar token e api h v n l _ Hv Hfit Hmin with "Hcode Hmalloc Hsize").
    iIntros "Hsize". by iApply (reserved_object_paths with "Hoom Hrefs Hw Hsize").
  Qed.
End Reserve.
