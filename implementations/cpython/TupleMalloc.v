From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import Thread GCTrackFrame GCNewFrame GCNew GCAllocRaw
  GCAllocFrame MemoryTable MemoryFrame MemoryApi MemoryGC NoMemoryGuard NoMemoryApi ReserveState
  ReservePool ReserveHeap ReserveLink ReserveAllocation TupleLimit TupleRaw.

Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable collecting word : Z -> iProp Σ.
  Local Notation heap := (reserve_heap env c d t interp cls mt).
  Local Notation recovery := (recovered env c d t interp cls mt).
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation services := (link_service c t interp collecting word).
  Local Notation entries := (recovery_code env c d).
  Implicit Types (R : loc -> iProp Σ) (F : iProp Σ).

  (* Exactly one continuation is needed. On failure the indicator has
     changed but the allocation counter and breaker bits are preserved.
     On success the GC prefix, raw body and allocation ticket are owned. *)
  Definition tuple_memory_cases pool z n R F :=
    ((recovery pool -∗ controls z -∗ F) ∧
      (∀ p, tuple_raw_body token n p -∗ gc_fresh p -∗ heap pool None -∗
        controls (after_link z) -∗ R p))%I.

  Lemma tuple_report_failure a xdec dec inc init pool z F :
    reporter env (report_no_memory a) xdec dec -∗ reserve_code env c d inc init -∗
    (thread_cell (thread_tls c) t -∗ heap pool None) -∗ controls z -∗
    (recovery pool -∗ controls z -∗ F) -∗ report_failure a c t F.
  Proof.
    iIntros "Hreport Hreserve Hclose Hcontrols Hfail Htls".
    iPoseProof (reserve_failure with "Hreport Hreserve Hclose") as "Hrun".
    iApply (wp_wand with "(Hrun Htls)"). iIntros (v) "[-> Hafter]".
    iSplit; first done. by iApply ("Hfail" with "Hafter Hcontrols").
  Qed.

  Lemma tuple_malloc_service a g xdec dec inc init sched b get_type pool z n R F :
    0 < n -> (allocations_count z + 1) ∈ i32 ->
    entries a g xdec dec inc init -∗ services a sched b get_type -∗
    malloc_api (aligned_ticket token) ObjectDomain (object_malloc a) -∗
    heap pool None -∗ controls z -∗ tuple_memory_cases pool z n R F -∗
    allocator_entries a c g ∗ thread_cell (thread_tls c) t ∗
    allocator_service a c t (tuple_bytes n) R F.
  Proof.
    iIntros (Hn Hinc) "(Halloc & Hreport & Hreserve) Hservices #Hmalloc Hpool Hctrl Hcases".
    iDestruct (reserve_tls with "Hpool") as "[Htls Hrestore]".
    iFrame "Halloc Htls". rewrite /allocator_service.
    destruct (decide (tuple_bytes n > max_int i64 - 16)).
    { iDestruct "Hcases" as "[Hfail _]".
      by iApply (tuple_report_failure with "Hreport Hreserve Hrestore Hctrl Hfail"). }
    iIntros (size Hsize).
    iPoseProof ("Hmalloc" $! size (16 + tuple_bytes n) with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "(%mem & %Hr & Hresult)".
    iDestruct "Hresult" as "[->|Hblock]".
    - iExists NULL_loc. iSplit; first done. iLeft. iSplit; first done.
      iDestruct "Hcases" as "[Hfail _]".
      by iApply (tuple_report_failure with "Hreport Hreserve Hrestore Hctrl Hfail").
    - iDestruct "Hblock" as (data [Hnz [_ [Hlen _]]]) "Hblock".
      iDestruct (open_tuple_memory token mem data n Hn Hlen with "Hblock") as "[Hprefix Hraw]".
      iExists mem. iSplit; first done. iRight. iExists (gc_object mem).
      iSplit; first by rewrite gc_head_object. iFrame "Hprefix". iIntros "Htls Hprefix".
      iPoseProof ("Hrestore" with "Htls") as "Hpool".
      iPoseProof (wp_link_reserved env c d t interp cls mt collecting word a sched b
        get_type _ pool z Hinc with "Hservices Hpool Hctrl Hprefix") as "Hlink".
      iApply (wp_wand with "Hlink"). iIntros (v) "(Hpool & Hctrl & Hfresh)".
      iDestruct "Hraw" as "(%Hlive & Htype & Hcount & Hbody)".
      iSplit; first done. iFrame "Htype Hcount". iDestruct "Hcases" as "[_ Hok]".
      by iApply ("Hok" with "Hbody Hfresh Hpool Hctrl").
  Qed.

  (* The Object-domain callback is shared with the generic memory API.
     CPython's malloc dispatcher and GC scheduling are checked separately. *)
  Definition tuple_malloc_entries a g : iProp Σ :=
    (∃ xdec dec inc init sched b get_type N tbl,
      entries a g xdec dec inc init ∗ services a sched b get_type ∗
      fntbl_entry (object_malloc a) (memory_body (reserve_runtime d) ObjectDomain MallocOp) ∗
      fixed_allocator N (reserve_runtime d) ObjectDomain tbl ∗
      malloc_callback (aligned_ticket token) ObjectDomain tbl)%I.

  Lemma tuple_malloc_reserved a g pool z n R F :
    0 < n -> (allocations_count z + 1) ∈ i32 ->
    tuple_malloc_entries a g -∗ heap pool None -∗ controls z -∗
    tuple_memory_cases pool z n R F -∗
    allocator_entries a c g ∗ thread_cell (thread_tls c) t ∗
    allocator_service a c t (tuple_bytes n) R F.
  Proof.
    iIntros (Hn Hinc) "Hentries Hpool Hctrl Hcases".
    iDestruct "Hentries" as (xdec dec inc init sched b get_type N tbl)
      "(Hcode & Hservices & Hmalloc & Htable & Hcallback)".
    iPoseProof (wp_malloc_api with "Hmalloc Htable Hcallback") as "Hapi".
    by iApply (tuple_malloc_service _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Hinc
      with "Hcode Hservices Hapi Hpool Hctrl Hcases").
  Qed.
End Allocation.
