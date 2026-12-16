From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields Payload ReserveFields ReserveCells Thread
  TupleSlots TupleArrayFrame TupleNewCode TupleNewFrame TupleZero.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section New.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_tuple_zero a f p n Φ :
    0 < n -> n ≤ max_int i64 ->
    number (tn_size f) n -∗ tn_index f ↦|it_layout i64| -∗ pointer_word (tn_tuple f) p -∗
    loc_in_bounds p (ly_size struct_tupleobject) -∗ inline_space (tuple_start p) (Z.to_nat n) -∗
    (tuple_cleared p n -∗ WP call_ptr (ta_track a) p {{ _, Φ (val_of_loc p) }}) -∗
    WPs Goto "#2" {{ tuple_new_blocks a f, tuple_new_post f Φ }}.
  Proof.
    iIntros (Hn Hfit) "Hn Hi Ht #Hp Hdst Hnext".
    tuple_new_jump. wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first done. iIntros (Hi) "Hi".
    iEval (rewrite inline_start) in "Hdst".
    iApply (wps_zero_loop a f p n [] (Z.to_nat n) _ Hfit
      ltac:(rewrite /= repeat_length; lia) with "Hp Ht [Hi] Hn Hdst").
    { iExists (i2v 0 i64). by iFrame. }
    iIntros "[%Ht Ht] Hi Hn Hdst".
    iSpecialize ("Hnext" with "Hdst").
    tuple_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local (tn_tuple f) p Ht) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ht"). iIntros "Ht".
    iApply (wp_wand with "Hnext"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply ("Hcast" with "Ht"). iIntros "Ht". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht". by iFrame.
  Qed.

  (* All signed sizes are accepted here. A negative size reaches
     tuple_alloc, which must report the error and return NULL. *)
  Theorem wp_PyTuple_New a api iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (tuple_new_body a) -∗
    (if decide (n = 0) then WP Call (Val (ta_empty a)) [] {{ Φ }}
      else WP Call (Val (ta_alloc a)) [Val iv] {{ tuple_initialized a n Φ }}) -∗
    WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hnext".
    iApply (wp_tuple_new_frame _ _ _ _ _ Hv with "Hfn"). iIntros (f Hn) "Hn Hi Ht".
    tuple_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n = 0)) as [->|Hnz].
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. tuple_new_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (v) "HΦ". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn". by iFrame.
    - rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. tuple_new_jump. tuple_new_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
      iApply (wp_wand with "Hnext"). iIntros (v) "[[-> HΦ]|Halloc]".
      + iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
        iIntros (Ht) "Ht". wps_bind. iApply wp_left_operand.
        iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
        iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. tuple_new_jump. iApply wps_return.
        iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
        iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht". by iFrame.
      + iDestruct "Halloc" as (p [-> Hpos]) "(#Hp & Hdst & Htrack)".
        iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
        iIntros (Ht) "Ht". wps_bind. iApply wp_left_operand.
        iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
        iAssert (loc_in_bounds p 0) as "#Hb".
        { iApply (loc_in_bounds_shorten with "Hp"). lia. }
        iApply (wp_test_nonnull with "Hb"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        tuple_new_jump. have [_ Hfit] := val_to_Z_in_range _ _ _ Hv.
        iApply (wps_tuple_zero a f p n Φ Hpos Hfit with "[Hn] Hi [$Ht] Hp Hdst Htrack"); last done.
        iExists iv. by iFrame.
  Qed.
End New.
