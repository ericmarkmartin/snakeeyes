From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text Codecs.
From SnakeEyes.CAPI Require Import Unary Memory Reference StringBuffers Codecs.
From SnakeEyes.CPython Require Import MemoryGC MemoryTable MemoryFrame MemoryApi
  MemCopyModel BytePrefix CStringLength BytesNewFrame BytesNewInit
  BytesStringCode BytesStringFrame BytesStringAllocate BytesStringApi.
From SnakeEyes.Examples.Codecs Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Lemma bytes_string_dispatch d api scan N tbl :
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    fntbl_entry (bn_copy d) memcpy_body -∗
    fntbl_entry (bn_empty d) (impl_bytes_get_empty (bn_runtime d)) -∗
    loc_in_bounds (bn_runtime d) (ly_size struct_runtime) -∗ bytes_initializer d -∗
    fntbl_entry (bn_alloc d) (memory_body (bn_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (bn_runtime d) ObjectDomain tbl -∗
    malloc_callback (aligned_ticket token) ObjectDomain tbl -∗ bytes_string_entries token d api scan.
  Proof.
    iIntros "Hfn Hscan Hcopy Hempty Hrt Hinit Hmalloc Htable Hcb".
    iFrame "Hfn Hscan Hempty Hrt Hinit Hcopy". by iApply (wp_malloc_api with "Hmalloc Htable Hcb").
  Qed.

  Theorem wp_client_unsized_bytes d client api scan N tbl :
    fntbl_entry client (impl_client_bytes api) -∗
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    fntbl_entry (bn_copy d) memcpy_body -∗
    fntbl_entry (bn_empty d) (impl_bytes_get_empty (bn_runtime d)) -∗
    loc_in_bounds (bn_runtime d) (ly_size struct_runtime) -∗ bytes_initializer d -∗
    fntbl_entry (bn_alloc d) (memory_body (bn_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (bn_runtime d) ObjectDomain tbl -∗
    malloc_callback (aligned_ticket token) ObjectDomain tbl -∗
    bytes_string_registry token model runtime owned d -∗
    unsized_spec model runtime owned (CopyBytes Bytes) client.
  Proof.
    iIntros "Hclient Hfn Hscan Hcopy Hempty Hrt Hinit Hmalloc Htable Hcb Hregistry".
    iPoseProof (bytes_string_dispatch with
      "Hfn Hscan Hcopy Hempty Hrt Hinit Hmalloc Htable Hcb") as "Hcode".
    iApply (wp_unsized _ _ _ false with "Hclient").
    by iApply (wp_PyBytes_FromString with "Hcode Hregistry").
  Qed.

  (* The caller owns an arbitrary terminated sequence, possibly with
     embedded zero bytes. The call reads only the first C string
     and returns the entire original read fraction. *)
  Theorem wp_client_bytes_prefix d client api scan src q bs w :
    fntbl_entry client (impl_client_bytes api) -∗ bytes_string_entries token d api scan -∗
    bytes_string_paths token model runtime owned d (byte_prefix bs) w -∗
    src ↦{q} terminated bs -∗
    WP call_ptr client src {{ v, src ↦{q} terminated bs ∗
      object_post runtime owned (input_call model (CopyBytes Bytes)
        (byte_val <$> byte_prefix bs) w) v }}.
  Proof.
    iIntros "Hclient Hcode Hpaths Hsrc". iApply (wp_forward_ptr with "Hclient").
    destruct (byte_prefix_terminated bs) as [suffix Hsuffix].
    iEval (rewrite /terminated Hsuffix fmap_app heap_mapsto_app) in "Hsrc".
    iDestruct "Hsrc" as "[Hprefix Hrest]".
    iPoseProof (wp_bytes_string_source _ _ _ _ _ _ _ _ _ _ _ (byte_prefix_clean bs)
      with "Hcode Hpaths Hprefix") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hprefix $]".
    iEval (rewrite /terminated Hsuffix fmap_app heap_mapsto_app). by iSplitL "Hprefix".
  Qed.
End Client.
