From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.CPython Require Import SequenceCheck MemoryGC MemoryTable MemoryFrame MemoryApi
  NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve TupleReserve GCTrackFrame
  ASCIIMask MemCopyModel ObjectRelease ReleaseCode BytesNewFrame BytesNewRow BytesNewMemory
  BytesNewInit BytesGrowth BytesTemporary BytesReserve BytesViewGuard BytesViewRelease BytesViewCycle.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy.

Local Open Scope Z_scope.

Section Full.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma bytes_cycle_dispatch d e r new view drop xdec dec N table :
    fntbl_entry new (bytes_new_body d) -∗
    fntbl_entry (bn_size d) (bytes_size_body d) -∗ bytes_initializer d -∗
    fntbl_entry (bn_copy d) memcpy_body -∗
    fntbl_entry (bn_alloc d) (memory_body (bn_runtime d) ObjectDomain MallocOp) -∗
    bytes_counted e view -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗ fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    release_entries dec (bn_runtime d) r -∗
    fntbl_entry (re_free r) (memory_body (bn_runtime d) ObjectDomain FreeOp) -∗
    fixed_allocator N (bn_runtime d) ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback (aligned_ticket token) ObjectDomain table -∗
    bytes_cycle_entries token d e r new view drop.
  Proof.
    iIntros "Hnew Hsize Hinit Hcopy Halloc Hview Hdrop Hxdec Hrel Hfree #Htable Hmalloc Hreturn".
    iFrame "Hcopy Hview". iSplitL "Hnew Hsize Hinit Halloc Hmalloc".
    - by iApply (dispatch_bytes_new with "Hnew Hsize Hinit Halloc Htable Hmalloc").
    - iExists xdec, dec. iFrame "Hdrop Hxdec".
      by iApply (dispatch_release with "Hrel Hfree Htable Hreturn").
  Qed.

  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  (* Seven or more bytes satisfy the full record bound from the exact
     allocation alone. A null return from the installed malloc callback
     takes the actual MemoryError reserve path. *)
  Theorem wp_client_copy_first_reserved client d e r new view drop src q iv bs flags w :
    bn_runtime d = reserve_runtime pool ->
    val_to_Z iv i64 = Some (Z.of_nat (length bs)) ->
    (7 ≤ length bs)%nat -> Z.of_nat (length bs) ≤ bytes_limit ->
    bytes_flag flags = true ->
    fntbl_entry client (impl_client_copy_first view new drop) -∗
    bytes_cycle_entries token d e r new view drop -∗ recovery_entries env c pool (bn_oom d) -∗
    src ↦{q} scan_bytes bs -∗ type_flags (bn_type d) flags -∗
    static_bytes_class d r -∗ heap w None -∗
    WP call_index client src iv {{ copy_result (byte_val <$> bs)
      (bytes_cycle_saved d r flags src q bs (recovery w))
      (bytes_cycle_saved d r flags src q bs (heap w None)) }}.
  Proof.
    iIntros (Hrt Hi Hn Hlimit Hflag) "Hfn Hentries Hoom Hsrc Hflags [Hclass Hslots] Hheap".
    iDestruct (share_reserve_tracer with "Hheap") as "[Htrace Hheap]".
    iApply (wp_client_copy_first_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi ltac:(lia) Hflag
      with "Hfn Hentries [] Hsrc Hflags [Hclass Hslots Htrace] Hheap").
    - by iApply bytes_bounds_large.
    - rewrite /temporary_heap /release_fields Hrt. by iFrame.
    - iIntros "Htrace Hheap". rewrite /temporary_report bool_decide_false; last lia.
      iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hheap") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[-> $]". iFrame "Htrace".
      by rewrite val_to_of_loc.
  Qed.
End Full.
