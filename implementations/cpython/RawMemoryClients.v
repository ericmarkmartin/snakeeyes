From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.Examples.Memory Require Import Code Proof.
From SnakeEyes.CPython Require Import MemoryTable MemoryFrame MemoryApi MemoryClients
  RawMemoryCode RawMemoryBlock RawMemoryApi.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable tbl : allocator_table.

  Local Notation logical := (raw_ticket token).

  (* The same backend can be installed for each allocator domain.
     Each proof starts at the client and ends at the C library. *)
  Theorem wp_raw_malloc_client N rt d client api libc :
    fntbl_entry client (malloc_body d api) -∗ fntbl_entry api (memory_body rt d MallocOp) -∗
    fixed_allocator N rt d tbl -∗ fntbl_entry (mem_malloc tbl) (impl__PyMem_RawMalloc libc) -∗
    libc_malloc token d libc -∗ malloc_api logical d client.
  Proof.
    iIntros "Hclient Hapi Htable Hfn Hlib".
    iApply (wp_malloc_client with "Hclient Hapi Htable").
    by iApply (wp_raw_malloc with "Hfn Hlib").
  Qed.

  Theorem wp_raw_calloc_client N rt d client api libc :
    fntbl_entry client (calloc_body d api) -∗ fntbl_entry api (memory_body rt d CallocOp) -∗
    fixed_allocator N rt d tbl -∗ fntbl_entry (mem_calloc tbl) (impl__PyMem_RawCalloc libc) -∗
    libc_calloc token d libc -∗ calloc_api logical d client.
  Proof.
    iIntros "Hclient Hapi Htable Hfn Hlib".
    iApply (wp_calloc_client with "Hclient Hapi Htable").
    by iApply (wp_raw_calloc with "Hfn Hlib").
  Qed.

  Theorem wp_raw_realloc_client N rt d client api libc :
    fntbl_entry client (realloc_body d api) -∗ fntbl_entry api (memory_body rt d ReallocOp) -∗
    fixed_allocator N rt d tbl -∗ fntbl_entry (mem_realloc tbl) (impl__PyMem_RawRealloc libc) -∗
    libc_realloc token d libc -∗ realloc_api logical d client.
  Proof.
    iIntros "Hclient Hapi Htable Hfn Hlib".
    iApply (wp_realloc_client with "Hclient Hapi Htable").
    by iApply (wp_raw_realloc with "Hfn Hlib").
  Qed.

  Theorem wp_raw_free_client N rt d client api libc :
    fntbl_entry client (free_body d api) -∗ fntbl_entry api (memory_body rt d FreeOp) -∗
    fixed_allocator N rt d tbl -∗ fntbl_entry (mem_free tbl) (impl__PyMem_RawFree libc) -∗
    libc_free token d libc -∗ free_api logical d client.
  Proof.
    iIntros "Hclient Hapi Htable Hfn Hlib".
    iApply (wp_free_client with "Hclient Hapi Htable").
    by iApply (wp_raw_free with "Hfn Hlib").
  Qed.

  Theorem wp_raw_resize_client N rt client api libc p old v n :
    size_arg v n ->
    fntbl_entry client (impl_client_resize_or_keep api) -∗
    fntbl_entry api (memory_body rt MemDomain ReallocOp) -∗ fixed_allocator N rt MemDomain tbl -∗
    fntbl_entry (mem_realloc tbl) (impl__PyMem_RawRealloc libc) -∗
    libc_realloc token MemDomain libc -∗ input_block NULL_loc (owned_block logical) MemDomain p old -∗
    WP call_index client p v {{ kept logical p old n }}.
  Proof.
    iIntros (Hv) "Hclient Hapi Htable Hfn Hlib Hold".
    iPoseProof (wp_raw_realloc with "Hfn Hlib") as "Hcallback".
    by iApply (wp_resize_client logical tbl N rt client api p old v n Hv
      with "Hclient Hapi Htable Hcallback Hold").
  Qed.

  Theorem wp_raw_zero_client N rt client calloc free libc_c libc_f :
    fntbl_entry client (impl_client_read_zero calloc free) -∗
    fntbl_entry calloc (memory_body rt MemDomain CallocOp) -∗
    fntbl_entry free (memory_body rt MemDomain FreeOp) -∗ fixed_allocator N rt MemDomain tbl -∗
    fntbl_entry (mem_calloc tbl) (impl__PyMem_RawCalloc libc_c) -∗
    fntbl_entry (mem_free tbl) (impl__PyMem_RawFree libc_f) -∗
    libc_calloc token MemDomain libc_c -∗ libc_free token MemDomain libc_f -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v i32 = Some 0 ∨ val_to_Z v i32 = Some (-1)⌝ }}.
  Proof.
    iIntros "Hclient Hcalloc Hfree Htable Hc Hf Hlibc Hlibf".
    iApply (wp_zero_client logical tbl with "Hclient Hcalloc Hfree Htable [Hc Hlibc]").
    - by iApply (wp_raw_calloc with "Hc Hlibc").
    - by iApply (wp_raw_free with "Hf Hlibf").
  Qed.
End Clients.
