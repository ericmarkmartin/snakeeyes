From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import Increment MemoryGC MemoryTable MemoryFrame MemoryApi
  BufferStorage BytesWriter BytesResizeFrame BytesResizeRow BytesResizeCleanup
  BytesResizeStorage BytesNewFrame BytesNewRow BytesNewMemory BytesNewInit
  BytesNewAllocate BytesNewSize BytesNewCopy BytesNewFinish BytesNew.

Local Open Scope Z_scope.

Section Growth.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Err R : iProp Σ).

  Definition bytes_constructor d api :=
    (fntbl_entry api (bytes_new_body d) ∗ bytes_size_entries token d)%I.

  Lemma dispatch_bytes_new d api N tbl :
    fntbl_entry api (bytes_new_body d) -∗
    fntbl_entry (bn_size d) (bytes_size_body d) -∗ bytes_initializer d -∗
    fntbl_entry (bn_alloc d) (memory_body (bn_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (bn_runtime d) ObjectDomain tbl -∗
    malloc_callback (aligned_ticket token) ObjectDomain tbl -∗ bytes_constructor d api.
  Proof.
    iIntros "Hapi Hsize Hinit Hmalloc Htable Hcb".
    iFrame "Hapi Hsize Hinit". by iApply (wp_malloc_api with "Hmalloc Htable Hcb").
  Qed.

  (* The writer temporarily opens the type pointer and the payload,
     retaining the count, size, hash, terminator and allocation token.
     Its cleanup receives back the whole private record. *)
  Lemma bytes_for_growth d p n :
    bytes_record token d p n -∗ growth_owner p (bn_type d) ∗
      (growth_owner p (bn_type d) -∗ byte_block (p +ₗ 32) n -∗ bytes_private token d p n).
  Proof.
    iIntros "((%Hp & #Hbounds & Hticket) & ((#Htype & Hword) & Hmeta) & Hhash & Hend)".
    iSplitL "Hword"; first by iFrame.
    iIntros "[_ Hword] Hroom". iFrame. by iFrame "#".
  Qed.

  Definition bytes_release w d n refs R :=
    (∀ p, bytes_private token d p n -∗ low_count (bn_type d) (incremented refs) -∗
      WP call_ptr (we_dec w) p {{ _, R }})%I.

  Definition bytes_growth_paths w d n refs Err R :=
    (low_count (bn_type d) refs ∗
      bytes_paths d n (low_count (bn_type d) refs -∗ Err) (bytes_release w d n refs R))%I.

  Theorem grow_with_bytes g w d n refs Err R :
    (7 ≤ n)%nat -> bytes_constructor d (ge_new_bytes g) -∗
    bytes_growth_paths w d n refs Err R -∗ growth_request g n Err (growth_release w n R).
  Proof.
    iIntros (Hn) "[Hnew Hsize] [Htype Hpaths]". iIntros (v Hv).
    iPoseProof (wp_PyBytes_FromStringAndSize_regular token d _ NULL_loc 1%Qp v n None refs _ _
      Hv ltac:(lia) ltac:(done)
      with "Hnew [] Hsize [] Htype Hpaths []") as "Hcall"; [done|by iApply bytes_bounds_large|done|].
    iApply (wp_wand with "Hcall"). iIntros (r) "[_ [[%Hr Hfail]|Halloc]]".
    - iLeft. iSplit; first done. iDestruct "Hfail" as "[Hresume Href]".
      by iApply "Hresume".
    - iDestruct "Halloc" as (p Hr) "(Htest & Hrec & Hroom & Href & Hrelease)".
      iRight. iExists p. iSplit; first done. iFrame "Htest". iExists (bn_type d).
      iDestruct (bytes_for_growth with "Hrec") as "[Howner Hclose]". iFrame "Howner Hroom".
      iIntros "Howner Hroom". by iApply ("Hrelease" with "(Hclose Howner Hroom) Href").
  Qed.

  Theorem writer_with_bytes e w g d n refs Err R :
    growth_entries e w g -∗ bytes_constructor d (ge_new_bytes g) -∗
    (if bool_decide (n ≤ 512)%nat then R else bytes_growth_paths w d n refs Err R) -∗
    writer_services e w n Err R.
  Proof.
    iIntros "Hentries Hctor Hpaths". rewrite /writer_services. case_bool_decide; first done.
    iExists g. iFrame "Hentries". iApply (grow_with_bytes with "Hctor Hpaths"). lia.
  Qed.
End Growth.
