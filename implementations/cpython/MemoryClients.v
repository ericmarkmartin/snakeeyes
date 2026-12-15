From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.Examples.Memory Require Import Code Proof.
From SnakeEyes.CPython Require Import MemoryTable MemoryFrame MemoryApi.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable tbl : allocator_table.

  Theorem wp_malloc_client N rt d client api :
    fntbl_entry client (malloc_body d api) -∗ fntbl_entry api (memory_body rt d MallocOp) -∗
    fixed_allocator N rt d tbl -∗ malloc_callback token d tbl -∗ malloc_api token d client.
  Proof.
    iIntros "Hclient Hapi Htable Hcallback". iApply (wp_malloc with "Hclient").
    by iApply (wp_malloc_api with "Hapi Htable Hcallback").
  Qed.

  Theorem wp_calloc_client N rt d client api :
    fntbl_entry client (calloc_body d api) -∗ fntbl_entry api (memory_body rt d CallocOp) -∗
    fixed_allocator N rt d tbl -∗ calloc_callback token d tbl -∗ calloc_api token d client.
  Proof.
    iIntros "Hclient Hapi Htable Hcallback". iApply (wp_calloc with "Hclient").
    by iApply (wp_calloc_api with "Hapi Htable Hcallback").
  Qed.

  Theorem wp_realloc_client N rt d client api :
    fntbl_entry client (realloc_body d api) -∗ fntbl_entry api (memory_body rt d ReallocOp) -∗
    fixed_allocator N rt d tbl -∗ realloc_callback token d tbl -∗ realloc_api token d client.
  Proof.
    iIntros "Hclient Hapi Htable Hcallback". iApply (wp_realloc with "Hclient").
    by iApply (wp_realloc_api with "Hapi Htable Hcallback").
  Qed.

  Theorem wp_free_client N rt d client api :
    fntbl_entry client (free_body d api) -∗ fntbl_entry api (memory_body rt d FreeOp) -∗
    fixed_allocator N rt d tbl -∗ free_callback token d tbl -∗ free_api token d client.
  Proof.
    iIntros "Hclient Hapi Htable Hcallback". iApply (wp_free with "Hclient").
    by iApply (wp_free_api with "Hapi Htable Hcallback").
  Qed.

  Theorem wp_resize_client N rt client api p old v n :
    size_arg v n ->
    fntbl_entry client (impl_client_resize_or_keep api) -∗
    fntbl_entry api (memory_body rt MemDomain ReallocOp) -∗
    fixed_allocator N rt MemDomain tbl -∗ realloc_callback token MemDomain tbl -∗
    input_block NULL_loc (owned_block token) MemDomain p old -∗
    WP call_index client p v {{ kept token p old n }}.
  Proof.
    iIntros (Hv) "Hclient Hapi Htable Hcallback Hold".
    iPoseProof (wp_realloc_api with "Hapi Htable Hcallback") as "Hrealloc".
    by iApply (wp_resize_or_keep _ _ _ _ _ _ _ Hv with "Hclient Hrealloc Hold").
  Qed.

  Theorem wp_zero_client N rt client calloc free :
    fntbl_entry client (impl_client_read_zero calloc free) -∗
    fntbl_entry calloc (memory_body rt MemDomain CallocOp) -∗
    fntbl_entry free (memory_body rt MemDomain FreeOp) -∗
    fixed_allocator N rt MemDomain tbl -∗
    calloc_callback token MemDomain tbl -∗ free_callback token MemDomain tbl -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v i32 = Some 0 ∨ val_to_Z v i32 = Some (-1)⌝ }}.
  Proof.
    iIntros "Hclient Hcalloc Hfree #Htable Halloc Hrelease".
    iPoseProof (wp_calloc_api with "Hcalloc Htable Halloc") as "Hcalloc".
    iPoseProof (wp_free_api with "Hfree Htable Hrelease") as "Hfree".
    by iApply (wp_read_zero with "Hclient Hcalloc Hfree").
  Qed.
End Clients.
