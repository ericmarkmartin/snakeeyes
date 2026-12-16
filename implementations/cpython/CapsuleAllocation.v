From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import Thread GCHeader GCNewFrame GCNew GCLinks
  GCTrackFrame GCInterpreter GCControlState GCAllocCode GCAllocRaw GCAllocFrame GCScheduling
  GCLinkFrame GCAllocLink MemoryGC MemoryTable MemoryFrame MemoryApi
  CapsuleInit CapsuleMemory CapsuleHeap.

Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable a : allocator_env.
  Variable c : track_env.
  Variable e : schedule_env.
  Variable g : gc_new_env.
  Variable t interp : loc.
  Implicit Types (R : loc -> iProp Σ) (F : iProp Σ).

  Definition capsule_allocated R p : iProp Σ :=
    (thread_cell (thread_tls c) t ∗ interpreter_field t interp ∗ R p)%I.

  (* Every successful request returns its ticket. The scheduler only
     sees the GC controls, never the uninitialized capsule fields. *)
  Definition capsule_case R F :=
    storage_case token a e t interp 10 (λ p, capsule_ticket token p ∗ R p)%I F.

  Theorem wp_capsule_allocator tp R F :
    allocator_entries a c g -∗ link_entries a c e -∗
    loc_in_bounds interp (ly_size struct__is) -∗
    thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗
    malloc_api (aligned_ticket token) ObjectDomain (object_malloc a) -∗
    capsule_case R F -∗
    gc_allocator g tp 64 (capsule_request token (capsule_allocated R))
      (linked_failure c t interp F).
  Proof.
    iIntros "Halloc Hlink #Hbound Htls Hfield Hmalloc Hcase".
    iPoseProof (storage_malloc_from_api token a e t interp 64 10 _ _ eq_refl
      with "Hmalloc Hcase") as "Hraw".
    iApply (wp_gc_alloc_storage _ _ _ _ _ _ _ 64 10 capsule_blank
      with "[] Halloc Hlink Hbound Htls Hfield Hraw").
    - done.
    - iIntros (mem). by iApply capsule_memory.
    - iIntros (p) "Htls Hfield Hblank Hgc [Hticket HR]". by iFrame.
  Qed.

  Theorem wp_capsule_malloc N rt table tp R F :
    allocator_entries a c g -∗ link_entries a c e -∗
    loc_in_bounds interp (ly_size struct__is) -∗
    thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗
    fntbl_entry (object_malloc a) (memory_body rt ObjectDomain MallocOp) -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    capsule_case R F -∗
    gc_allocator g tp 64 (capsule_request token (capsule_allocated R))
      (linked_failure c t interp F).
  Proof.
    iIntros "Halloc Hlink Hbound Htls Hfield Hmalloc Htable Hcb Hcase".
    iPoseProof (wp_malloc_api with "Hmalloc Htable Hcb") as "Hapi".
    by iApply (wp_capsule_allocator with "Halloc Hlink Hbound Htls Hfield Hapi Hcase").
  Qed.
End Allocation.
