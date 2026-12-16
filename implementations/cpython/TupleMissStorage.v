From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import Increment SequenceCheck GCLinks GCTrackFrame GCNewFrame
  GCType GCHeader GCReference GCNewVar GCNewVarStorage InitFrame InitVar GenericSize
  GCAllocFrame MemoryTable MemoryFrame MemoryApi MemoryGC NoMemoryGuard
  ReserveState ReservePool ReserveHeap ReserveLink ReserveAllocation ReserveRollback
  ReserveTrackPlain TupleLimit TupleGC TupleRaw TupleWordBlock TupleReserve TupleFallback.

Local Open Scope Z_scope.

Section Cold.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable collecting word : Z -> iProp Σ.
  Local Notation heap := (reserve_heap env c d t interp error_class mt).
  Local Notation recovery := (recovered env c d t interp error_class mt).
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation rt := (reserve_runtime d).

  Definition tuple_alloc_services a var : iProp Σ :=
    (removable_recovery env c d a (gv_gc var) ∗
      (∃ sched b get_type, link_service c t interp collecting word a sched b get_type) ∗
      fntbl_entry (object_malloc a) (memory_body rt ObjectDomain MallocOp))%I.

  Definition tuple_fresh_storage n pool z p :=
    (tuple_payload_space n p ∗ tuple_ticket token n p ∗ gc_fresh p ∗
       heap pool None ∗ controls (after_link z))%I.

  (* A failed request returns with the original accounting and the
     selected exception pending. A successful request retains the ticket
     for exactly the allocated GC prefix, variable header and slots. *)
  Lemma wp_cold_storage a var api iv n flags ty pool z N table :
    val_to_Z iv i64 = Some n -> 1 ≤ n ≤ 20 -> plain_gc_flags flags ->
    runtime_global (header_code (gv_init var)) = rt ->
    (allocations_count z + 1) ∈ i32 ->
    variable_entries var api iv n -∗ tuple_alloc_services a var -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    type_flags ty flags -∗ instance_extent ty tuple_layout -∗ low_count ty (max_int u32) -∗
    heap pool None -∗ controls z -∗
    WP call_index api ty iv {{ variable_result var ty flags tuple_layout n
      (tuple_fresh_storage n pool z) (recovery pool ∗ controls z)%I }}.
  Proof.
    iIntros (Hv Hn Hflags Hrt Hinc) "Hvar (Hreport & Hlink & Hmalloc) Htable Hcallback
      Hflags Hextent Hcls Hheap Hctrl".
    have Hfits : 0 ≤ n ≤ tuple_limit.
    { rewrite (tuple_limit_iff n) /tuple_bytes. change (0 ≤ n ∧ 24 + 8 * n ≤ 2^63-1). lia. }
    have Hsize : ¬ tuple_bytes n > max_int i64 - 16.
    { change (¬ 24 + 8 * n > 2^63-1-16). lia. }
    have Hwords := tuple_word_extent n (proj1 Hfits).
    iDestruct (lend_tracer with "Hheap") as "[Htrace Hrestore]".
    iDestruct (tracer_share with "Htrace") as "[Htrace Hshare]".
    iPoseProof ("Hrestore" with "Hshare") as "Hheap".
    iApply (wp__PyObject_GC_NewVar _ _ _ _ _ _ _ _ _ Hv (tuple_fits n Hfits) Hflags
      with "Hvar [Hflags Hextent Hcls Htrace]").
    { rewrite /variable_type Hrt. iFrame "Hextent Hcls Htrace". done. }
    rewrite tuple_extent.
    iPoseProof (prepare_plain_recovery with "Hreport Hheap") as "Hready".
    iPoseProof (wp_malloc_api with "Hmalloc Htable Hcallback") as "Hapi".
    iDestruct "Hlink" as (sched b get_type) "Hlink".
    iApply (wp_gc_alloc_layout_with env c d t interp error_class mt token collecting word
      a (gv_gc var) _ sched b get_type ty _ _
      (λ p, size_space p ∗ tuple_payload_space n p)%I _ _ _ Hsize Hwords Hinc
      with "Hready Hlink Hapi Hctrl []").
    - iIntros (mem). by iApply (tuple_word_memory n mem ltac:(lia)).
    - iIntros (p) "[$ Hpayload] Hfresh Hticket Hheap Hctrl".
      iFrame "Hpayload Hfresh Hheap Hctrl". by rewrite /tuple_ticket -Hwords Nat2Z.id.
  Qed.
End Cold.
