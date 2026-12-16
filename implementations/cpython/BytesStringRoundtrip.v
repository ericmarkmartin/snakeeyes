From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import SequenceCheck GCReference NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitReserve TupleReserve GCTrackFrame BytePrefix BytesNewFrame BytesNewRow
  BytesNewMemory BytesNewAllocate ObjectRelease BytesTemporary BytesReserve BytesViewFrame BytesViewGuard
  BytesStringAllocate BytesStringApi BytesStringViews.
Require SnakeEyes.Examples.Codecs.Code.

Local Open Scope Z_scope.

Section Roundtrip.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  Definition string_restored d r flags (R : iProp Σ) :=
    (type_flags (bn_type d) flags ∗ temporary_heap d r ∗ R)%I.

  (* The generated codecs client creates a fresh object out of the
     first NUL-free prefix. Two string_buffers clients recover that
     prefix at the same address. Returning both loans enables the
     last-reference destructor and free callback. *)
  Theorem wp_bytes_prefix_then_views d e r create api get ptr check view drop
      src q bs s old flags w :
    let prefix := byte_prefix bs in
    bn_runtime d = reserve_runtime pool -> bytes_flag flags = true ->
    (7 ≤ length prefix)%nat -> Z.of_nat (length prefix) ≤ bytes_limit ->
    fntbl_entry create (Examples.Codecs.Code.impl_client_bytes api) -∗
    bytes_string_entries token d api (bv_strlen e) -∗
    bytes_string_readers token d e r get ptr check view drop -∗
    recovery_entries env c pool (bn_oom d) -∗ type_flags (bn_type d) flags -∗
    static_bytes_class d r -∗ heap w None -∗
    src ↦{q} terminated bs -∗ pointer_out s (Some old) None -∗
    WP call_ptr create src {{ v, src ↦{q} terminated bs ∗
      (⌜val_to_loc v = Some NULL_loc⌝ ∗ pointer_out s (Some old) None ∗
        string_restored d r flags (recovery w) ∨
       ∃ p, ⌜v = val_of_loc p ∧ p ≠ NULL_loc⌝ ∗
        bytes_string_views get check drop p s old prefix (string_restored d r flags (heap w None))) }}.
  Proof.
    iIntros (prefix Hrt Hflag Hlen Hlimit) "Hcreate (Hfn & #Hscan & _ & _ & Hstorage)
      Hreaders Hoom Hflags [Hclass Hslots] Hheap Hsrc Hout".
    iApply (wp_forward_ptr with "Hcreate").
    destruct (byte_prefix_terminated bs) as [suffix Hsuffix].
    iEval (rewrite /terminated Hsuffix fmap_app heap_mapsto_app) in "Hsrc".
    iDestruct "Hsrc" as "[Hprefix Hrest]".
    iDestruct (share_reserve_tracer with "Hheap") as "[Htrace Hheap]".
    iPoseProof (wp_PyBytes_FromString_regular token d api (bv_strlen e) src q prefix (max_int u32)
      (tracer_disabled (bn_runtime d) ∗ recovery w)%I
      (tracer_disabled (bn_runtime d) ∗ heap w None)%I
      (byte_prefix_clean bs) ltac:(lia) Hlimit
      with "Hfn Hscan Hstorage [] Hclass [Htrace Hheap Hoom] Hprefix") as "Hcall".
    { by iApply bytes_bounds_large. }
    { rewrite /bytes_allocate_paths Hrt. iSplit.
      - iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hheap") as "Hfail".
        iApply (wp_wand with "Hfail"). iIntros (v) "[-> $]". iFrame "Htrace".
        by rewrite val_to_of_loc.
      - iFrame "Htrace". iIntros "Htrace". by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hprefix Hresult]".
    iSplitL "Hprefix Hrest".
    { iEval (rewrite /terminated Hsuffix fmap_app heap_mapsto_app). by iSplitL "Hprefix". }
    iDestruct "Hresult" as "[[%Hv [[Htrace Herr] Hclass]]|Hfresh]".
    - iLeft. by iFrame.
    - iDestruct "Hfresh" as (p [-> Hnz]) "(_ & Hloaded & Hclass & Htrace & Hheap)".
      iRight. iExists p. iSplit; first done.
      iApply (wp_bytes_string_views _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hflag (byte_prefix_clean bs)
        with "Hreaders Hflags [$Htrace $Hslots] Hloaded Hout").
      iIntros "Hflags Hfields". iFrame "Hheap Hflags Hfields". done.
  Qed.
End Roundtrip.
