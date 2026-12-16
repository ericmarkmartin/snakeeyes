From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Construction SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Increment Thread GCInterpreter GCLinkFields GCTrackFrame GCTrack
  GCHeader GCNewCode GCReference InitVar NoMemoryGuard ReserveCells ReserveState ReservePool
  ReserveHeap InitReserve MemoryErrorCode ListNewCode ListFreelist ListNewObject TupleArrayFrame
  TupleSlots TupleCollectModel TupleLimit TupleAlloc TupleSupply TupleTracking
  TuplePoolCode TuplePoolFields TuplePoolFrame TupleRecycle.

Local Open Scope Z_scope.

Lemma cache_interpreter_size :
  ly_size MemoryErrorCode.struct__is = ly_size ListNewCode.struct__is.
Proof. reflexivity. Qed.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env c d t interp error_class mt).

  Lemma reserve_cache_context :
    reserve_thread c t interp = freelist_context (thread_tls c) t interp.
  Proof.
    exact (f_equal (λ n, (loc_in_bounds interp n ∗ thread_cell (thread_tls c) t ∗
      interpreter_field t interp)%I) cache_interpreter_size).
  Qed.

  Lemma lend_freelists pool :
    heap pool None -∗
    freelist_context (thread_tls c) t interp ∗
    (freelist_context (thread_tls c) t interp -∗ heap pool None).
  Proof.
    iIntros "(Hclass & Hpending & Hpool)".
    iDestruct "Hpool" as "[Hctx Hkeep]".
    rewrite -reserve_cache_context.
    iFrame "Hctx". iIntros "Hctx". iFrame "Hclass Hpending".
    by iFrame.
  Qed.

  Lemma lend_tracer_pending pool err :
    heap pool err -∗ tracer_disabled (reserve_runtime d) ∗
    (tracer_disabled (reserve_runtime d) -∗ heap pool err).
  Proof.
    iIntros "(Hclass & Hpending & Hpool)".
    iDestruct "Hpool" as "(Hctx & Hhead & Hcount & Hchain & Htype & Hlo & Htrace & Hrest)".
    iFrame "Htrace". iIntros "Htrace". iFrame "Hclass Hpending". by iFrame.
  Qed.

  Lemma lend_tracer pool :
    heap pool None -∗ tracer_disabled (reserve_runtime d) ∗
    (tracer_disabled (reserve_runtime d) -∗ heap pool None).
  Proof. apply lend_tracer_pending. Qed.

  Lemma track_tuple_reserved a p pool :
    track_entries c (ta_track a) -∗ gc_fresh p -∗ heap pool None -∗
    tuple_tracking heap a p.
  Proof.
    iIntros "Hentries Hfresh (Hclass & Hpending & Hpool)".
    iDestruct "Hpool" as "((#Hb & Htls & Hfield) & Hhead & Hcount & Hchain &
      Htype & Hlo & Htrace & Hgen & Hg)".
    iExists c, t, interp, (young_head interp), (tracked_objects pool).
    iFrame "Hentries Hfresh Hg". iSplitL "Htls Hfield Hgen"; first by iFrame.
    iIntros "(Htls & Hfield & Hgen) Hg".
    iExists (ReserveWorld (free_errors pool) (tracked_objects pool ++ [p])).
    iFrame "Hclass Hpending". rewrite /reserve_store /reserve_thread /=. by iFrame.
  Qed.

  Context `{Countable Id}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable effects : sequence_effects Id loc.
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation sources := (tuple_sources ptr outside heap effects).
  Implicit Types (w : sequence_world Id) (n : Z).

  (* An occupied bucket is sufficient to construct a tuple without
     either a raw allocator or an out-of-memory service. *)
  Definition cache_hit cache e a w n x : iProp Σ :=
    (∃ next k helper,
      ⌜tc_tls cache = thread_tls c ∧ 1 ≤ n ≤ 20 ∧
       ptr x ≠ NULL_loc ∧ new_tuple_at effects w x ∧ outside x = 0%nat ∧ 1 ≤ k⌝ ∗
      cache_entries cache (tu_pop e) ∗ track_entries c (ta_track a) ∗
      fntbl_entry (tc_new cache) (impl__Py_NewReference helper) ∗
      fntbl_entry helper (impl_new_reference (reserve_runtime d)) ∗
      pointer_word (tuple_head interp (n-1)) (ptr x) ∗
      signed_cell (tuple_count interp (n-1)) k ∗
      gc_fresh (ptr x) ∗ loc_in_bounds (ptr x) (ly_size struct_tupleobject) ∗
      count_space (ptr x) ∗ type_word (ptr x) (ptr cls) ∗ size_word (ptr x) n ∗
      pointer_word (tuple_start (ptr x)) next ∗
      inline_space ((tuple_start (ptr x)) offset{void*}ₗ 1) (Z.to_nat (n-1)) ∗
      low_count (ptr cls) (max_int u32))%I.

  Lemma tuple_cache_reserved cache e a w n x :
    cache_hit cache e a w n x -∗ sources e a w n.
  Proof.
    iDestruct 1 as (next k helper (Htls & Hn & Hx & Hnew & Hout & Hk))
      "(Hentries & Htrack & Href & Haux & Hhead & Hk & Hfresh & Hb & Hcount & Htype &
        Hsize & Hlink & Hspace & Hcls)".
    iExists cache, t, interp. iFrame "Hentries". iIntros (iv pool Hv) "Hpool".
    iDestruct (lend_freelists with "Hpool") as "[Hctx Hclose]".
    rewrite Htls. iFrame "Hctx". iIntros "Hctx".
    iPoseProof ("Hclose" with "Hctx") as "Hpool".
    rewrite decide_True; last done. iExists (ptr x). iFrame "Hhead".
    rewrite decide_False; last done.
    iDestruct (lend_tracer with "Hpool") as "[Htrace Hclose]".
    iExists x, next, k, (reserve_runtime d), helper. iSplit; first done. iSplit; first done.
    iFrame "Hb Hcount Htype Hsize Hlink Hspace Hk Hcls Htrace Href Haux".
    iIntros "_ _ Htrace". iApply (track_tuple_reserved with "Htrack Hfresh").
    by iApply ("Hclose" with "Htrace").
  Qed.

  Lemma tuple_overflow_reserved cache e a w n :
    tc_tls cache = thread_tls c -> n > tuple_limit ->
    (∀ pool, on_build_error effects AllocationFailed w (selected_error interp pool) w) ->
    cache_entries cache (tu_pop e) -∗ recovery_entries env c d (tu_memory e) -∗
    sources e a w n.
  Proof.
    iIntros (Htls Hn Herr) "Hentries Hreport".
    have Hlimit : 20 < tuple_limit by vm_compute.
    iExists cache, t, interp. iFrame "Hentries". iIntros (iv pool Hv) "Hpool".
    iDestruct (lend_freelists with "Hpool") as "[Hctx Hclose]".
    rewrite Htls. iFrame "Hctx". iIntros "Hctx".
    iPoseProof ("Hclose" with "Hctx") as "Hpool".
    rewrite decide_False; last lia. rewrite /tuple_refill decide_True; last done.
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hreport Hpool") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[-> Hpool]". iSplit; first done.
    iExists (consume_reserve pool), (selected_error interp pool). iFrame. iPureIntro. apply Herr.
  Qed.
End Reserve.
