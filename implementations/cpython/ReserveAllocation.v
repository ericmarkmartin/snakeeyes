From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import CFunctionStorage Thread GCLinks GCTrackFrame GCTrack GCLinkFields GCType GCNewFrame
  GCNew GCFunction GCAllocRaw GCAllocFrame GCAlloc MemoryTable MemoryFrame MemoryApi MemoryGC
  NoMemoryGuard NoMemoryApi ReserveState ReservePool ReserveHeap ReserveLink.

Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap e c d t interp cls mt).
  Local Notation recovery := (recovered e c d t interp cls mt).

  Definition recovery_code a g xdec dec inc init : iProp Σ :=
    (allocator_entries a c g ∗ reporter e (report_no_memory a) xdec dec ∗
      reserve_code e c d inc init)%I.

  Lemma reserve_failure a xdec dec inc init w :
    reporter e (report_no_memory a) xdec dec -∗ reserve_code e c d inc init -∗
    (thread_cell (thread_tls c) t -∗ heap w None) -∗ report_failure a c t (recovery w).
  Proof.
    iIntros "Hreport Hreserve Hrestore Htls".
    by iApply (wp_report_reserve with "Hreport Hreserve (Hrestore Htls)").
  Qed.

  (* The allocation has two exclusive continuations. Success can
     forget any extra information about the generation. Failure may
     need that very information to dispose of an unpublished object
     after reporting the error. The same linear heap serves both. *)
  Definition prepared_recovery a g w (F : iProp Σ) :=
    (allocator_entries a c g ∗ ∃ G, reserve_heap_with e c d t interp cls mt G w None ∗
      ((G -∗ gc_generation (young_head interp) (tracked_objects w)) ∧
       (reserve_heap_with e c d t interp cls mt G w None -∗
        WP call_ptr (report_no_memory a) t {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ F }})))%I.

  Lemma prepare_recovery a g xdec dec inc init w :
    recovery_code a g xdec dec inc init -∗ heap w None -∗ prepared_recovery a g w (recovery w).
  Proof.
    iIntros "(Hentries & Hreport & Hreserve) Hw". iFrame "Hentries".
    iExists (gc_generation (young_head interp) (tracked_objects w)).
    iSplitL "Hw"; first done. iSplit; first by iIntros "$".
    iIntros "Hw". by iApply (wp_report_reserve with "Hreport Hreserve Hw").
  Qed.

  (* Oversized requests never reach the allocation backend. *)
  Theorem wp_gc_alloc_overflow a g xdec dec inc init (tp : loc) u v n w :
    val_to_Z u u64 = Some n -> val_to_Z v u64 = Some 16 -> n > max_int i64 - 16 ->
    recovery_code a g xdec dec inc init -∗ heap w None -∗
    WP Call (Val (allocate_gc g)) [Val tp; Val u; Val v] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ recovery w }}.
  Proof.
    iIntros (Hu Hv Hbig) "(Halloc & Hreport & Hreserve) Hw".
    iDestruct (reserve_tls with "Hw") as "[Htls Hrestore]".
    iPoseProof (wp_gc_alloc a c g tp t n (λ _, False)%I (recovery w)
      with "Halloc Htls [Hreport Hreserve Hrestore]") as "Hgc".
    { rewrite /allocator_service decide_True; last done.
      by iApply (reserve_failure with "Hreport Hreserve Hrestore"). }
    iPoseProof ("Hgc" $! u v with "[] []") as "Hcall"; [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hfail|Hok]"; first done.
    by iDestruct "Hok" as (p) "(_ & _ & _ & _ & %Hfalse)".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable collecting word : Z -> iProp Σ.
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation services := (link_service c t interp collecting word).

  Definition reserved_block k w z p : iProp Σ :=
    (blank_fields p ∗ class_field k p None ∗ gc_fresh p ∗
      token ObjectDomain (gc_head p) (method_extent k) ∗
      heap w None ∗ controls (after_link z))%I.

  (* Both branches consume the same thread, exception and generation
     resources. A successful request schedules GC if needed. Failure
     leaves the allocation counter and breaker unchanged, but may
     transfer a reserve exception onto the generation list. *)
  Theorem wp_gc_alloc_layout_with a g F sched b get_type tp bytes words
      (fields R : loc -> iProp Σ) w z :
    ¬ bytes > max_int i64 - 16 -> Z.of_nat (word_extent words) = 16 + bytes ->
    (allocations_count z + 1) ∈ i32 ->
    prepared_recovery a g w F -∗ services a sched b get_type -∗
    malloc_api (aligned_ticket token) ObjectDomain (object_malloc a) -∗
    controls z -∗
    (∀ mem, word_array mem words -∗
      prefix_space (gc_object mem) ∗ raw_block fields (gc_object mem)) -∗
    (∀ p, fields p -∗ gc_fresh p -∗ token ObjectDomain (gc_head p) (word_extent words) -∗
      heap w None -∗ controls (after_link z) -∗ R p) -∗
    gc_allocator g tp bytes R (F ∗ controls z).
  Proof.
    iIntros (Hsmall Hwords Hinc) "(Halloc & %G & Hw & Hcases)
      Hservices Hmalloc Hctrl Hlayout Hresult".
    iDestruct (reserve_tls_with with "Hw") as "[Htls Hrestore]".
    iApply (wp_gc_alloc with "Halloc Htls").
    rewrite /allocator_service decide_False; last done.
    iIntros (size Hsize). iPoseProof (wp_storage_block _ _ _ _ _ Hwords Hsize with "Hmalloc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr|Hblock]".
    - iExists NULL_loc. iSplit; first done. iLeft. iSplit; first done.
      iDestruct "Hcases" as "[_ Hfail]".
      iIntros "Htls". iApply (wp_wand with "(Hfail (Hrestore Htls))").
      iIntros (v) "[-> Hafter]". by iFrame.
    - iDestruct "Hblock" as (mem [Hr Hnz]) "[Hticket Hwords]".
      iDestruct ("Hlayout" with "Hwords") as "[Hprefix Hraw]".
      iExists mem. iSplit; first done. iRight. iExists (gc_object mem).
      iSplit; first by rewrite gc_head_object. iFrame "Hprefix". iIntros "Htls Hprefix".
      iDestruct "Hcases" as "[Hforget _]".
      iPoseProof (reserve_links with "(Hrestore Htls) Hforget") as "Hw".
      iPoseProof (wp_link_reserved e c d t interp cls mt collecting word a sched b
        get_type _ w z Hinc with "Hservices Hw Hctrl Hprefix") as "Hlink".
      iApply (wp_wand with "Hlink"). iIntros (v) "(Hw & Hctrl & Hfresh)".
      iDestruct "Hraw" as "(%Hlive & Htype & Hcount & Hfields)".
      iSplit; first done. iFrame "Htype Hcount".
      iApply ("Hresult" with "Hfields Hfresh [Hticket] Hw Hctrl"). by rewrite gc_head_object.
  Qed.

  Theorem wp_gc_alloc_layout a g xdec dec inc init sched b get_type tp bytes words
      (fields R : loc -> iProp Σ) w z :
    ¬ bytes > max_int i64 - 16 -> Z.of_nat (word_extent words) = 16 + bytes ->
    (allocations_count z + 1) ∈ i32 ->
    recovery_code a g xdec dec inc init -∗ services a sched b get_type -∗
    malloc_api (aligned_ticket token) ObjectDomain (object_malloc a) -∗
    heap w None -∗ controls z -∗
    (∀ mem, word_array mem words -∗
      prefix_space (gc_object mem) ∗ raw_block fields (gc_object mem)) -∗
    (∀ p, fields p -∗ gc_fresh p -∗ token ObjectDomain (gc_head p) (word_extent words) -∗
      heap w None -∗ controls (after_link z) -∗ R p) -∗
    gc_allocator g tp bytes R (recovery w ∗ controls z).
  Proof.
    iIntros (Hsmall Hwords Hinc) "Hcode Hservices Hmalloc Hw Hctrl Hlayout Hresult".
    iPoseProof (prepare_recovery with "Hcode Hw") as "Hready".
    by iApply (wp_gc_alloc_layout_with a g (recovery w) sched b get_type tp bytes words
      fields R w z Hsmall Hwords Hinc with "Hready Hservices Hmalloc Hctrl Hlayout Hresult").
  Qed.

  Theorem wp_gc_alloc_reserved a g xdec dec inc init sched b get_type tp k w z :
    (allocations_count z + 1) ∈ i32 ->
    recovery_code a g xdec dec inc init -∗ services a sched b get_type -∗
    malloc_api (aligned_ticket token) ObjectDomain (object_malloc a) -∗
    heap w None -∗ controls z -∗
    gc_allocator g tp (function_size k) (reserved_block k w z) (recovery w ∗ controls z).
  Proof.
    iIntros (Hinc) "Hcode Hservices Hmalloc Hw Hctrl".
    have Hsmall : ¬ function_size k > max_int i64 - 16 by destruct k.
    iApply (wp_gc_alloc_layout _ _ _ _ _ _ _ _ _ _ _ (method_words k)
      (λ p, blank_fields p ∗ class_field k p None)%I _ _ _ Hsmall (method_request_size k) Hinc
      with "Hcode Hservices Hmalloc Hw Hctrl []").
    - iIntros (mem). by iApply function_memory.
    - iIntros (p) "[Hblank Hcls] Hfresh Hticket Hw Hctrl". by iFrame.
  Qed.

  Theorem wp_gc_new_reserved a g xdec dec inc init sched b get_type tp k w z N tbl api flags :
    plain_gc_flags flags -> (allocations_count z + 1) ∈ i32 ->
    gc_new_entries g api -∗ gc_type_data g tp flags (function_size k) -∗
    recovery_code a g xdec dec inc init -∗ services a sched b get_type -∗
    fntbl_entry (object_malloc a) (memory_body (reserve_runtime d) ObjectDomain MallocOp) -∗
    fixed_allocator N (reserve_runtime d) ObjectDomain tbl -∗
    malloc_callback (aligned_ticket token) ObjectDomain tbl -∗ heap w None -∗ controls z -∗
    WP call_ptr api tp {{ gc_new_result g tp flags (function_size k)
      (reserved_block k w z) (recovery w ∗ controls z) }}.
  Proof.
    iIntros (Hflags Hinc) "Hnew Htype Hrecovery Hlink Hmalloc Htable Hcallback Hw Hctrl".
    iPoseProof (wp_malloc_api with "Hmalloc Htable Hcallback") as "Hapi".
    iApply (wp__PyObject_GC_New _ _ _ _ _ _ _ Hflags with "Hnew Htype"); first by destruct k.
    by iApply (wp_gc_alloc_reserved _ _ _ _ _ _ _ _ _ _ _ _ _ Hinc
      with "Hrecovery Hlink Hapi Hw Hctrl").
  Qed.
End Allocation.
