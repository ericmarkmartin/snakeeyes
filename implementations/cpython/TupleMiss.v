From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Branch.
From SnakeEyes.CPython Require Import Increment SequenceCheck GCLinks GCTrackFrame GCNewFrame
  GCType GCHeader GCReference GCNewVar GCNewVarStorage InitFrame InitVar GenericSize
  GCAllocFrame MemoryTable MemoryFrame MemoryApi MemoryGC NoMemoryGuard
  ReserveState ReservePool ReserveHeap ReserveLink ReserveAllocation ReserveRollback
  GCLinkFields GCInterpreter GCInsertion GCRoundtrip TupleSlots TupleArrayFrame TupleAlloc TuplePoolFrame TuplePool TupleNewFrame TupleNew
  TupleLimit TupleGC TupleTracking TupleRaw TupleReserve TupleReturnCache TupleRollback TupleMissStorage.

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

  Local Notation recent := (recently_tracked env c d t interp error_class mt).
  Local Notation services := (tuple_alloc_services env c d t interp collecting word).

  Lemma wp_track_recent api pool p :
    plain_track_entries c api -∗ heap pool None -∗ gc_fresh p -∗
    WP call_ptr api p {{ _, recent pool p }}.
  Proof.
    iIntros "Hentries (Hclass & Hpending & (#Hb & Htls & Hfield) & Hhead & Hcount & Hchain &
      Htype & Hlo & Htrace & Hgen & Hg) Hfresh".
    iDestruct (split_gc_tail with "Hg") as (tail) "[Htail Hprefix]".
    iPoseProof (wp_plain_track_worker c t interp (young_head interp) tail p api
      with "Hentries [$Htls $Hfield $Hgen] Htail Hfresh") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[(Htls & Hfield & Hgen) Hinsert]".
    iAssert (reserve_thread c t interp) with "[Htls Hfield]" as "Hctx".
    { by iFrame. }
    iFrame "Hclass Hpending Hctx Hhead Hcount Hchain Htype Hlo Htrace Hgen".
    iExists tail. by iFrame.
  Qed.

  Definition miss_entries cache alloc build var api iv n :=
    (fntbl_entry api (tuple_new_body build) ∗
     fntbl_entry (ta_alloc build) (tuple_alloc_body alloc) ∗
     cache_entries cache (tu_pop alloc) ∗ plain_track_entries c (ta_track build) ∗
     variable_entries var (tu_gc alloc) iv n)%I.

  Definition miss_metadata ty flags n :=
    (type_flags ty flags ∗ instance_extent ty tuple_layout ∗ low_count ty (max_int u32) ∗
     tuple_bucket_cells interp n 0 NULL_loc)%I.

  Definition miss_result ty flags n pool z v :=
    (miss_metadata ty flags n ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ recovery pool ∗ controls z) ∨
       (∃ p, ⌜v = val_of_loc p ∧ p.2 ≠ 0⌝ ∗ recent pool p ∗ controls (after_link z) ∗
         tuple_ticket token n p ∗ cleared_tuple_block p ty n)))%I.

  (* On a miss the bucket remains empty through allocation, including
     on the error path. The new tuple, if any, is tracked only after
     the zeroing loop. Retain the last link for possible cancellation. *)
  Theorem wp_tuple_miss cache alloc build var api a iv n flags ty pool z N table :
    tc_tls cache = thread_tls c -> tu_type alloc = ty ->
    val_to_Z iv i64 = Some n -> 1 ≤ n ≤ 20 -> plain_gc_flags flags ->
    runtime_global (header_code (gv_init var)) = rt -> (allocations_count z + 1) ∈ i32 ->
    miss_entries cache alloc build var api iv n -∗ services a var -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    miss_metadata ty flags n -∗ heap pool None -∗ controls z -∗
    WP Call (Val api) [Val iv] {{ miss_result ty flags n pool z }}.
  Proof.
    iIntros (Htls Hty Hv Hn Hflags Hrt Hinc) "(Hnew & Halloc & Hpop & Htrack & Hvar)
      Hservices Htable Hcallback (Hflags & Hextent & Hcls & Hhead & Hcount) Hheap Hctrl".
    have Hlimit : 20 < tuple_limit by vm_compute.
    iApply (wp_PyTuple_New _ _ _ _ _ Hv with "Hnew"). rewrite decide_False; last lia.
    iApply (wp_tuple_alloc _ _ _ _ _ Hv with "Halloc"). rewrite /tuple_request decide_False; last lia.
    iApply (wp_maybe_freelist_pop cache t interp _ _ _ _ Hv ltac:(lia) with "Hpop").
    iDestruct (lend_freelists with "Hheap") as "[Hctx Hrestore]".
    rewrite /cache_request Htls decide_True; last done.
    iFrame "Hctx". iIntros "Hctx". iExists NULL_loc. iFrame "Hhead".
    iSplitR; first iApply wp_if_precond_null. rewrite decide_True; last done.
    iIntros "Hhead". iPoseProof ("Hrestore" with "Hctx") as "Hheap".
    iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
    rewrite decide_True; last done. rewrite /tuple_fallback decide_False; last lia.
    rewrite Hty.
    iPoseProof (wp_cold_storage env c d t interp error_class mt token collecting word
      a var (tu_gc alloc) iv n flags ty pool z N table Hv Hn Hflags Hrt Hinc with
      "Hvar Hservices Htable Hcallback Hflags Hextent Hcls Hheap Hctrl") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[(Hflags & Hextent & Hcls & _) Hres]".
    iDestruct "Hres" as (p ->) "[Htest Hres]".
    iExists p. iSplit; first done. iFrame "Htest".
    iAssert (miss_metadata ty flags n) with "[Hflags Hextent Hcls Hhead Hcount]" as "Hmeta".
    { iFrame "Hextent Hcls Hhead Hcount". done. }
    destruct (decide (p = NULL_loc)) as [->|Hnz].
    - iLeft. iSplit; first done. iFrame "Hmeta". iLeft. by iFrame.
    - iDestruct "Hres" as "((Hty & Hlo & Hhi & Hsize) & (#Hp & Hspace) & Hticket &
        Hfresh & Hheap & Hctrl)".
      iDestruct (loc_in_bounds_ptr_in_range with "Hp") as %[Hlo _].
      change (1 ≤ p.2) in Hlo.
      iRight. iExists p. iSplit; first by iPureIntro; split; [done|lia].
      iFrame "Hp Hspace". iIntros "Hslots".
      iPoseProof (wp_track_recent with "Htrack Hheap Hfresh") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "Hrecent". iFrame "Hmeta".
      iRight. iExists p. iSplit; first by iPureIntro; split; [done|lia].
      iFrame "Hrecent Hctrl Hticket Hp Hlo Hhi Hslots".
      iSplitL "Hty"; first by iApply type_word_borrow. by iApply tuple_size_word.
  Qed.
End Cold.
