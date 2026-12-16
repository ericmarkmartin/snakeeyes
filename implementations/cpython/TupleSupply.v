From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed Construction SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Stack.
From SnakeEyes.CPython Require Import Fields Increment CountWord SizeDispatch Payload
  BufferMethods ReservePool ListNewObject TupleCollectCode TupleArrayFrame TupleSlots
  TupleLimit TupleAlloc TupleCollectModel.

Local Open Scope Z_scope.

Section Supply.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation cls := (family_class effects TuplePayload).
  Implicit Types (w : sequence_world Id) (n : Z).

  Definition tuple_failure w :=
    (∃ pool err, ⌜on_build_error effects AllocationFailed w err w⌝ ∗ reserve pool (Some err))%I.

  (* The cache or variable-sized allocator supplies an untracked tuple,
     including its inline storage. The tracker's GC metadata is disjoint
     from both the array and the already published source. *)
  Definition tuple_blank a w n p :=
    (∃ x, ⌜p = ptr x ∧ new_tuple_at effects w x ∧ outside x = 0%nat⌝ ∗
       loc_in_bounds p (ly_size struct_tupleobject) ∗ low_count p 1 ∗ upper_half p ∗
       object_type p (ptr cls) ∗ var_size p n ∗ inline_space (tuple_start p) (Z.to_nat n) ∗
       low_count (ptr cls) (max_int u32) ∗
       WP call_ptr (ta_track a) p {{ _, ∃ pool, reserve pool None }})%I.

  Definition tuple_miss e a iv w n :=
    (if decide (n > tuple_limit)
     then WP Call (Val (tu_memory e)) [] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ tuple_failure w }}
     else WP call_index (tu_gc e) (tu_type e) iv
       {{ list_allocation (tuple_failure w) (tuple_blank a w n) }})%I.

  (* A positive count reaches maybe_freelist_pop. A cache miss must
     provide the next call selected by tuple_alloc's arithmetic check. *)
  Definition tuple_supply e a w n : iProp Σ :=
    (∀ iv pool, ⌜val_to_Z iv i64 = Some n⌝ -∗ reserve pool None -∗
       WP Call (Val (tu_pop e)) [Val iv]
         {{ list_allocation (tuple_miss e a iv w n) (tuple_blank a w n) }})%I.

  Definition tuple_supplied a w n v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ tuple_failure w) ∨
      (∃ p, ⌜v = val_of_loc p⌝ ∗ tuple_blank a w n p))%I.

  Lemma wp_tuple_storage e a iv w n pool :
    val_to_Z iv i64 = Some n -> 0 < n ->
    fntbl_entry (ta_alloc a) (tuple_alloc_body e) -∗ tuple_supply e a w n -∗
    reserve pool None -∗
    WP Call (Val (ta_alloc a)) [Val iv] {{ tuple_supplied a w n }}.
  Proof.
    iIntros (Hi Hn) "Hfn Hsupply Hreserve".
    iApply (wp_tuple_alloc _ _ _ _ _ Hi with "Hfn").
    rewrite /tuple_request decide_False; last lia.
    iSpecialize ("Hsupply" $! iv pool Hi with "Hreserve").
    iApply (wp_wand with "Hsupply"). iIntros (v) "Hresult".
    iDestruct "Hresult" as (p ->) "[Htest Hresult]".
    iExists p. iFrame. iSplit; first done. destruct (decide (p = NULL_loc)) as [->|Hne].
    - rewrite /tuple_miss /tuple_fallback. destruct (decide (n > tuple_limit)).
      + iApply (wp_wand with "Hresult"). iIntros (r) "[-> Hfail]".
        iSplit; first done. iLeft. by iFrame.
      + iApply (wp_wand with "Hresult"). iIntros (r) "Hgc".
        iDestruct "Hgc" as (q ->) "[Htest Hgc]".
        iExists q. iFrame. iSplit; first done. destruct (decide (q = NULL_loc)) as [->|Hq].
        * iLeft. by iFrame.
        * iRight. iExists q. by iFrame.
    - iRight. iExists p. by iFrame.
  Qed.
End Supply.
