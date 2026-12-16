From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text Codecs.
From SnakeEyes.CAPI Require Import Memory Codecs.
From SnakeEyes.CPython Require Import MemoryGC MemoryTable MemoryFrame MemoryApi
  MemCopyModel BytesNewCode BytesNewFrame BytesNewInit BytesGrowth BytesNewRegistry BytesNewApi.
From SnakeEyes.Examples.Codecs Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Theorem wp_client_sized_bytes d client api N tbl :
    fntbl_entry client (impl_client_sized_bytes api) -∗
    fntbl_entry api (bytes_new_body d) -∗
    fntbl_entry (bn_copy d) memcpy_body -∗
    fntbl_entry (bn_empty d) (impl_bytes_get_empty (bn_runtime d)) -∗
    loc_in_bounds (bn_runtime d) (ly_size struct_runtime) -∗
    fntbl_entry (bn_size d) (bytes_size_body d) -∗ bytes_initializer d -∗
    fntbl_entry (bn_alloc d) (memory_body (bn_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (bn_runtime d) ObjectDomain tbl -∗
    malloc_callback (aligned_ticket token) ObjectDomain tbl -∗
    bytes_registry token model runtime owned d -∗
    sized_input_spec model runtime owned (CopyBytes Bytes) client.
  Proof.
    iIntros "Hclient Hfn Hcopy Hempty Hrt Hsize Hinit Hmalloc Htable Hcb Hregistry".
    iPoseProof (dispatch_bytes_new with "Hfn Hsize Hinit Hmalloc Htable Hcb") as "Hnew".
    iApply (wp_sized _ _ _ AsBytes with "Hclient").
    iApply (wp_PyBytes_FromStringAndSize with "[-Hregistry] Hregistry"). by iFrame.
  Qed.
End Client.
