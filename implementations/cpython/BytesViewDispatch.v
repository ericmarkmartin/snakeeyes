From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.CPython Require Import SequenceCheck MemoryGC MemoryTable MemoryFrame MemoryApi
  NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve TupleReserve GCTrackFrame
  ASCIIMask MemCopyModel ObjectRelease ReleaseCode BytesNewFrame BytesNewRow BytesNewMemory
  BytesNewInit BytesGrowth BytesTemporary BytesReserve BytesViewGuard BytesViewRelease BytesViewCycle BytesViewReserve BytesNew UnicodeSized.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy.

Local Open Scope Z_scope.

Section Full.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  Theorem wp_client_copy_first_dispatch client d e r new view drop xdec dec N table
      src q iv bs flags w :
    bn_runtime d = reserve_runtime pool ->
    val_to_Z iv i64 = Some (Z.of_nat (length bs)) ->
    (7 ≤ length bs)%nat -> Z.of_nat (length bs) ≤ bytes_limit ->
    bytes_flag flags = true ->
    fntbl_entry client (impl_client_copy_first view new drop) -∗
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
    recovery_entries env c pool (bn_oom d) -∗
    src ↦{q} scan_bytes bs -∗ type_flags (bn_type d) flags -∗
    static_bytes_class d r -∗ heap w None -∗
    WP call_index client src iv {{ copy_result (byte_val <$> bs)
      (bytes_cycle_saved d r flags src q bs (recovery w))
      (bytes_cycle_saved d r flags src q bs (heap w None)) }}.
  Proof.
    iIntros (Hrt Hi Hn Hlimit Hflag) "Hfn Hnew Hsize Hinit Hcopy Halloc Hview Hdrop Hxdec
      Hrel Hfree Htable Hmalloc Hreturn Hoom Hsrc Hflags Hclass Hheap".
    iPoseProof (bytes_cycle_dispatch token with
      "Hnew Hsize Hinit Hcopy Halloc Hview Hdrop Hxdec Hrel Hfree Htable Hmalloc Hreturn")
      as "Hentries".
    by iApply (wp_client_copy_first_reserved with "Hfn Hentries Hoom Hsrc Hflags Hclass Hheap").
  Qed.

  (* The source, view and drop callbacks need no permissions on the
     negative-size path. The client forwards the constructor error. *)
  Theorem wp_client_copy_first_negative client d new view drop src iv i (Err : iProp Σ) :
    val_to_Z iv i64 = Some i -> i < 0 ->
    fntbl_entry client (impl_client_copy_first view new drop) -∗
    fntbl_entry new (bytes_new_body d) -∗
    WP text_set (bn_set d) (bn_system d) (bn_negative_msg d) {{ _, Err }} -∗
    WP call_index client src iv {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗ Err }}.
  Proof.
    iIntros (Hi Hneg) "Hfn Hnew Herr".
    iPoseProof (wp_copy_first client view new drop src iv i [] Err False%I Hi
      with "Hfn [Hnew Herr]") as "Hcall".
    { iApply (wp_PyBytes_FromStringAndSize_negative _ _ _ _ _ _ Hi Hneg with "Hnew").
      iApply (wp_wand with "Herr"). iIntros (r) "Herr". iLeft. iFrame. by rewrite val_to_of_loc. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[$|[_ []]]".
  Qed.
End Full.
