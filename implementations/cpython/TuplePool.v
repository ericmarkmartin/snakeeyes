From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch.
From SnakeEyes.CPython Require Import Fields LongWord ListNewCode ListFreelist
  TuplePoolCode TuplePoolFrame TuplePoolPop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Pop.
  Context `{!refinedcG Σ}.

  Lemma wp_maybe_freelist_pop c t interp api iv n Φ :
    val_to_Z iv i64 = Some n -> 0 ≤ n ->
    cache_entries c api -∗ cache_request c t interp n Φ -∗
    WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hv Hn) "(#Hfn & #Hlists & #Hget) [Hctx Hnext]".
    iApply (wp_cache_frame _ _ _ _ _ Hv with "Hfn").
    iIntros (f Hsize) "Hn Ha Hj Hp". cache_jump. wps_bind.
    iApply (wp_wand with "[Hctx]").
    { by iApply (wp__Py_object_freelists_GET with "Hlists Hget Hctx"). }
    iIntros (v) "[-> Hctx]".
    iAssert (loc_in_bounds interp (ly_size ListNewCode.struct__is)) as "#Hb".
    { by iDestruct "Hctx" as "[$ _]". }
    iPoseProof ("Hnext" with "Hctx") as "Hnext".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hsize Hv with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n = 0)) as [->|Hnz].
    - rewrite (bool_decide_true (0 = 0)); last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      cache_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hsize Hv with "Hn") as "Hn". by iFrame.
    - rewrite (bool_decide_false (n = 0)); last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      cache_jump. cache_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hsize Hv with "Hn"). iIntros "Hn".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 20 i64) 20); [done|done|]. iNext.
      iApply (wp_int_le _ _ _ n 20); [done|done|]. iNext.
      destruct (decide (1 ≤ n ≤ 20)) as [Hrange|Hbig].
      + rewrite (bool_decide_true (n ≤ 20)); last lia. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        by iApply (wps_tuple_bucket _ _ _ _ _ _ Hv Hrange Hsize Ha with "Hb Hn Ha Hj Hp Hnext").
      + rewrite (bool_decide_false (n ≤ 20)); last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        cache_jump. iPoseProof (forget_int _ _ _ _ Hsize Hv with "Hn") as "Hn".
        by iApply (wps_tuple_miss _ _ _ _ Ha with "Hn Ha Hj Hp Hnext").
  Qed.
End Pop.
