From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import Increment GCLinkFields ReserveCells ReservePool GCHeader
  GCNewCode GCReference InitVar ListFreelist ListNewObject TupleArrayFrame TupleSlots
  TupleCollectModel TupleLimit TupleAlloc TupleSupply TupleTracking TupleGC
  TuplePoolCode TuplePoolFields TuplePoolFrame TuplePool.

Local Open Scope Z_scope.

Section Recycle.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation blank := (tuple_blank ptr outside reserve effects).
  Local Notation failed := (tuple_failure reserve effects).
  Local Notation miss := (tuple_miss ptr outside reserve effects).
  Implicit Types (w : sequence_world Id) (n : Z).

  (* A detached tuple still has its original type and size. Its first
     element is a freelist link until the copying loop overwrites it. *)
  Definition detached_tuple c interp a w n p : iProp Σ :=
    (∃ x next k rt helper,
      ⌜p = ptr x ∧ new_tuple_at effects w x ∧ outside x = 0%nat⌝ ∗
      ⌜1 ≤ k⌝ ∗ loc_in_bounds p (ly_size struct_tupleobject) ∗
      count_space p ∗ type_word p (ptr cls) ∗ size_word p n ∗
      pointer_word (tuple_start p) next ∗
      inline_space ((tuple_start p) offset{void*}ₗ 1) (Z.to_nat (n-1)) ∗
      signed_cell (tuple_count interp (n-1)) k ∗
      low_count (ptr cls) (max_int u32) ∗ tracer_disabled rt ∗
      fntbl_entry (tc_new c) (impl__Py_NewReference helper) ∗
      fntbl_entry helper (impl_new_reference rt) ∗
      (pointer_word (tuple_head interp (n-1)) next -∗
       signed_cell (tuple_count interp (n-1)) (k-1) -∗ tracer_disabled rt -∗
       tuple_tracking reserve a p))%I.

  Lemma recycle_tuple c interp a w n p (R : iProp Σ) :
    0 < n -> p ≠ NULL_loc ->
    detached_tuple c interp a w n p -∗
    tuple_pop c interp (n-1) p (list_allocation R (blank a w n)).
  Proof.
    iIntros (Hn Hp) "Hdet".
    iDestruct "Hdet" as (x next k rt helper Hx Hk)
      "(#Hb & Hcnt & Htype & Hsize & Hlink & Hspace & Hk & Hcls & Hrt & Hnew & Haux & Htrack)".
    iExists next, k. iFrame "Hlink Hk". iSplit; first done. iSplit; first done.
    iIntros "Hhead Hk Hlink".
    iPoseProof (wp__Py_NewReference with "Hnew Haux Hcnt Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hlo & Hhi & Hrt)".
    iPoseProof ("Htrack" with "Hhead Hk Hrt") as "Htrack".
    iExists p. iSplit; first done. iSplitR.
    { iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hb"). lia. }
    rewrite decide_False; last done.
    iApply (tuple_blank_from_shell with "[Hlink Hspace Htrack] Hcls [Hlo Hhi Htype Hsize]").
    - iExists x. iSplit; first done. iSplit; first done. iFrame "Htrack".
      have -> : Z.to_nat n = S (Z.to_nat (n-1)) by lia.
      simpl. iFrame "Hspace". by iApply forget_word.
    - by iFrame.
  Qed.

  Definition tuple_refill e a iv w n : iProp Σ :=
    (if decide (n > tuple_limit)
       then WP Call (Val (tu_memory e)) [] {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ failed w }}
       else tuple_gc_service ptr outside reserve effects e a iv w n)%I.

  Lemma refill_tuple e a iv w n :
    val_to_Z iv i64 = Some n -> 0 ≤ n ->
    tuple_refill e a iv w n -∗ miss e a iv w n.
  Proof.
    iIntros (Hv Hn) "Hrefill". rewrite /tuple_refill /tuple_miss.
    destruct (decide (n > tuple_limit)); first done.
    by iApply (wp_tuple_gc _ _ _ _ _ _ _ _ _ Hv ltac:(lia) with "Hrefill").
  Qed.

  Definition tuple_bucket_state c interp e a iv w n : iProp Σ :=
    (∃ p, pointer_word (tuple_head interp (n-1)) p ∗
      if decide (p = NULL_loc)
        then pointer_word (tuple_head interp (n-1)) p -∗ tuple_refill e a iv w n
        else detached_tuple c interp a w n p)%I.

  Lemma open_tuple_bucket c interp e a iv w n :
    val_to_Z iv i64 = Some n -> 0 < n ->
    tuple_bucket_state c interp e a iv w n -∗
    tuple_bucket c interp (n-1) (list_allocation (miss e a iv w n) (blank a w n)).
  Proof.
    iIntros (Hv Hn) "(%p & Hhead & Hstate)". iExists p. iFrame "Hhead".
    destruct (decide (p = NULL_loc)) as [->|Hp].
    - iSplitR; first iApply wp_if_precond_null. iIntros "Hhead".
      iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      rewrite decide_True; last done. iApply (refill_tuple _ _ _ _ _ Hv ltac:(lia)). by iApply "Hstate".
    - iAssert (loc_in_bounds p 0) as "#Hb".
      { iDestruct "Hstate" as (x next k rt helper) "(_ & _ & #Hb & _)".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iSplitR; first by iApply wp_if_precond_alloc.
      by iApply (recycle_tuple _ _ _ _ _ _ _ Hn Hp with "Hstate").
  Qed.

  (* The caller lends enough TLS state for _Py_object_freelists_GET.
     A miss may reuse that very state during allocation. *)
  Definition tuple_sources e a w n : iProp Σ :=
    (∃ c t interp, cache_entries c (tu_pop e) ∗
      ∀ iv pool, ⌜val_to_Z iv i64 = Some n⌝ -∗ reserve pool None -∗
        freelist_context (tc_tls c) t interp ∗
        (freelist_context (tc_tls c) t interp -∗
         if decide (1 ≤ n ≤ 20) then tuple_bucket_state c interp e a iv w n
         else tuple_refill e a iv w n))%I.

  Theorem tuple_supply_from_cache e a w n :
    0 < n -> tuple_sources e a w n -∗ tuple_supply ptr outside reserve effects e a w n.
  Proof.
    iIntros (Hn) "(%c & %t & %interp & Hentries & Hsource)". iIntros (iv pool Hv) "Hreserve".
    iDestruct ("Hsource" $! iv pool Hv with "Hreserve") as "[Hctx Hopen]".
    iApply (wp_maybe_freelist_pop c t interp _ _ _ _ Hv ltac:(lia) with "Hentries").
    iFrame "Hctx". iIntros "Hctx". iPoseProof ("Hopen" with "Hctx") as "Hopen".
    destruct (decide (1 ≤ n ≤ 20)).
    - by iApply (open_tuple_bucket _ _ _ _ _ _ _ Hv Hn with "Hopen").
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      rewrite decide_True; last done. by iApply (refill_tuple _ _ _ _ _ Hv ltac:(lia) with "Hopen").
  Qed.
End Recycle.
