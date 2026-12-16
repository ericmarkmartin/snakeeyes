From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed Construction SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Fields Increment GCTrackFrame GCHeader GCReference
  GCType GCNewFrame GCNewVar GCNewVarStorage GenericSize InitFrame InitVar
  NoMemoryGuard ReserveState ReserveCells ReservePool ReserveHeap ReserveLink
  TuplePoolFields TuplePoolFrame TupleLimit TupleAlloc TupleArrayFrame TupleCollectModel
  TupleSupply TupleTracking TupleGC TupleRecycle TupleReserve TupleRaw TupleMalloc.

Local Open Scope Z_scope.

Section Fallback.
  Context `{Countable Id, !refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable collecting word : Z -> iProp Σ.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable effects : sequence_effects Id loc.
  Local Notation heap := (reserve_heap env c d t interp error_class mt).
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation table := (tuple_malloc_entries env c d t interp token collecting word).
  Local Notation cases :=
    (tuple_memory_cases env c d t interp error_class mt token collecting word).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation sources := (tuple_sources ptr outside heap effects).
  Implicit Types (w : sequence_world Id) (n : Z).

  (* The reference tracer is read by the normal header initializer and
     by the reserve exception path, both through the same runtime. *)
  Lemma tracer_share rt :
    tracer_disabled rt -∗ tracer_disabled rt ∗ tracer_disabled rt.
  Proof.
    iIntros "(#Hrt & #Ht & %Ha & %q & Hptr)".
    iDestruct "Hptr" as "[Hleft Hright]".
    iSplitL "Hleft"; iFrame "Hrt Ht".
    - iSplit; first done. iExists (q/2)%Qp. done.
    - iSplit; first done. iExists (q/2)%Qp. done.
  Qed.

  (* The allocator ticket identifies a free address in the current
     graph. The callback may choose any identity satisfying this fact. *)
  Definition tuple_addresses w n :=
    (∀ p, tuple_ticket token n p -∗
      ⌜∃ x, p = ptr x ∧ new_tuple_at effects w x ∧ outside x = 0%nat⌝)%I.

  Definition tuple_storage_request e a w n : iProp Σ :=
    (∃ var alloc flags z,
      ⌜tu_type e = ptr cls ∧ plain_gc_flags flags ∧
       runtime_global (header_code (gv_init var)) = reserve_runtime d ∧
       (allocations_count z + 1)%Z ∈ i32⌝ ∗
      variable_entries var (tu_gc e) (i2v n i64) n ∗
      collector_flags (ptr cls) flags ∗ instance_extent (ptr cls) tuple_layout ∗
      low_count (ptr cls) (max_int u32) ∗
      table alloc (gv_gc var) ∗ controls z ∗ track_entries c (ta_track a) ∗
      tuple_addresses w n)%I.

  Lemma tuple_post_allocation a var flags w n pool z :
    on_build_error effects AllocationFailed w (selected_error interp pool) w ->
    track_entries c (ta_track a) -∗ tuple_addresses w n -∗
    cases pool z n (tuple_gc_body ptr outside heap effects var flags a w n)
      (tuple_gc_failure ptr heap effects var flags w).
  Proof.
    iIntros (Herr) "Htrack Haddress". iSplit.
    - iIntros "Hfail _ _".
      iExists (consume_reserve pool), (selected_error interp pool). iSplit; first done.
      done.
    - iIntros (p) "(Hsize & Hb & Harray & Hticket) Hfresh Hpool _".
      iFrame "Hsize". iIntros "_".
      iDestruct ("Haddress" with "Hticket") as %(x & Hx & Hnew & Hout).
      iExists x. iSplit; first done. iFrame "Hb Harray".
      by iApply (track_tuple_reserved with "Htrack Hfresh Hpool").
  Qed.

  Lemma tuple_refill_reserved e a iv w n pool :
    0 < n ≤ tuple_limit ->
    on_build_error effects AllocationFailed w (selected_error interp pool) w ->
    tuple_storage_request e a w n -∗ heap pool None -∗
    tuple_refill ptr outside heap effects e a iv w n.
  Proof.
    iIntros (Hn Herr) "Hrequest Hpool".
    iDestruct "Hrequest" as (var alloc flags z (Ht & Hflags & Hrt & Hinc))
      "(Hentries & Hflags & Hextent & Hlow & Htable & Hctrl & Htrack & Haddress)".
    iPoseProof (tuple_post_allocation a var flags w n pool z Herr
      with "Htrack Haddress") as "Hcases".
    iDestruct (lend_tracer with "Hpool") as "[Htrace Hrestore]".
    iDestruct (tracer_share with "Htrace") as "[Htrace Hshare]".
    iPoseProof ("Hrestore" with "Hshare") as "Hpool".
    iDestruct (tuple_malloc_reserved env c d t interp error_class mt token collecting word
      alloc (gv_gc var) pool z n _ _ (proj1 Hn) Hinc with "Htable Hpool Hctrl Hcases")
      as "(Halloc & Htls & Hservice)".
    rewrite /tuple_refill decide_False; last lia.
    iExists var, flags, alloc, c, t. iSplit; first done.
    iSplitL "Hentries"; first done. iFrame "Halloc Htls Hservice".
    rewrite /variable_type Hrt. by iFrame.
  Qed.

  Definition tuple_cache_miss cache e n :=
    (⌜tc_tls cache = thread_tls c⌝ ∗ cache_entries cache (tu_pop e) ∗
      if decide (1 ≤ n ≤ 20) then pointer_word (tuple_head interp (n-1)) NULL_loc
      else emp)%I.

  Lemma tuple_miss_reserved cache e a w n :
    0 < n ≤ tuple_limit ->
    (∀ pool, on_build_error effects AllocationFailed w (selected_error interp pool) w) ->
    tuple_cache_miss cache e n -∗ tuple_storage_request e a w n -∗ sources e a w n.
  Proof.
    iIntros (Hn Herr) "(%Htls & Hentries & Hmiss) Hstorage".
    iExists cache, t, interp. iFrame "Hentries". iIntros (iv pool Hv) "Hpool".
    iDestruct (lend_freelists with "Hpool") as "[Hctx Hrestore]".
    rewrite Htls. iFrame "Hctx". iIntros "Hctx".
    iPoseProof ("Hrestore" with "Hctx") as "Hpool".
    iPoseProof (tuple_refill_reserved e a iv w n pool Hn (Herr pool)
      with "Hstorage Hpool") as "Hrefill".
    destruct (decide (1 ≤ n ≤ 20)); last done.
    iExists NULL_loc. iFrame "Hmiss". rewrite decide_True; last done. by iIntros "_".
  Qed.
End Fallback.
