From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Ternary Memory.
From SnakeEyes.CPython Require Import GCHeader GCType GCNewFrame GCNew GCTrackFrame GCAllocFrame
  MemoryTable MemoryFrame MemoryApi MemoryGC NoMemoryGuard ReserveState ReservePool ReserveHeap
  ReserveLink ReserveAllocation CapsuleCheck CapsuleInit CapsuleNew CapsuleMemory CapsuleHeap.

Local Open Scope Z_scope.

Section Reserved.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable collecting word : Z -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c d t interp cls mt).
  Local Notation recovery := (recovered env c d t interp cls mt).
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation services := (link_service c t interp collecting word).

  (* The pending field is shared between the scheduler and memory-error
     recovery. On failure the controls are unchanged and the selected
     exception is installed. No partially initialized capsule escapes. *)
  Theorem wp_capsule_prepared e api msg alloc flags payload name destructor
      a g F sched b get_type w z N table :
    plain_gc_flags flags -> (allocations_count z + 1) ∈ i32 ->
    fntbl_entry api (cap_new e msg alloc) -∗ loc_in_bounds payload 0 -∗
    gc_new_entries g alloc -∗ gc_type_data g (cap_base e) flags 64 -∗
    prepared_recovery env c d t interp cls mt a g w F -∗ services a sched b get_type -∗
    fntbl_entry (object_malloc a) (memory_body (reserve_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (reserve_runtime d) ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗ controls z -∗
    WP call_three api payload (val_of_loc name) destructor
      {{ capsule_result token e g flags payload name destructor
           (λ _, heap w None ∗ controls (after_link z))%I (F ∗ controls z)%I }}.
  Proof.
    iIntros (Hflags Hinc) "Hapi Hp Hnew Htype Hcode Hlink Hmalloc Htable Hcb Hctrl".
    iApply (wp_capsule_gc _ _ _ _ _ _ _ _ _ _ _ _ Hflags with "Hapi Hp Hnew Htype").
    iPoseProof (wp_malloc_api with "Hmalloc Htable Hcb") as "Hmalloc".
    iApply (wp_gc_alloc_layout_with env c d t interp cls mt token collecting word
      a g F sched b get_type _ 64 10 capsule_blank _ w z
      ltac:(done) eq_refl Hinc with "Hcode Hlink Hmalloc Hctrl []").
    - iIntros (mem). by iApply capsule_memory.
    - iIntros (p) "Hblank Hfresh Hticket Hw Hctrl". by iFrame.
  Qed.

  Theorem wp_capsule_reserved e api msg alloc flags payload name destructor
      a g xdec dec inc init sched b get_type w z N table :
    plain_gc_flags flags -> (allocations_count z + 1) ∈ i32 ->
    fntbl_entry api (cap_new e msg alloc) -∗ loc_in_bounds payload 0 -∗
    gc_new_entries g alloc -∗ gc_type_data g (cap_base e) flags 64 -∗
    recovery_code env c d a g xdec dec inc init -∗ services a sched b get_type -∗
    fntbl_entry (object_malloc a) (memory_body (reserve_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (reserve_runtime d) ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗ heap w None -∗ controls z -∗
    WP call_three api payload (val_of_loc name) destructor
      {{ capsule_result token e g flags payload name destructor
           (λ _, heap w None ∗ controls (after_link z))%I (recovery w ∗ controls z)%I }}.
  Proof.
    iIntros (Hflags Hinc) "Hapi Hp Hnew Htype Hcode Hlink Hmalloc Htable Hcb Hw Hctrl".
    iPoseProof (prepare_recovery with "Hcode Hw") as "Hready".
    by iApply (wp_capsule_prepared e api msg alloc flags payload name destructor
      a g (recovery w) sched b get_type w z N table Hflags Hinc with
      "Hapi Hp Hnew Htype Hready Hlink Hmalloc Htable Hcb Hctrl").
  Qed.
End Reserved.
