From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells ByteArrayView ByteArrayExports
  GCMalloc UnicodeSized ByteArrayNewFrame ByteArrayDrop ByteArrayDropData.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Destructor.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition array_warning e Q :=
    (WP text_set (ad_set e) (ad_system e) (ad_msg e)
      {{ _, WP Call (Val (ad_print e)) [] {{ _, Q }} }})%I.

  (* Return the field to the callback context before raising or
     printing an error. After reentry the current buffer and type
     must be supplied to the continuation. *)
  Theorem wp_bytearray_dealloc api e p n Q :
    fntbl_entry api (array_drop_body e) -∗ array_exports p n -∗
    (array_exports p n -∗ if decide (n > 0)
      then array_warning e (array_drop_data e p Q)
      else array_drop_data e p Q) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hcount Hnext".
    iApply (wp_pointer_blocks "self" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". array_new_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_array_exports a p n with "[$Ha] Hcount"); first done.
    iIntros (v Hv) "Ha Hcount". iSpecialize ("Hnext" with "Hcount").
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n > 0)) as [Hpos|Hnonpos].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      array_new_jump. wps_bind. iApply (wp_wand with "Hnext"). iIntros (u) "Hprint".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_wand with "Hprint"). iIntros (r) "Hdata".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_array_drop_data with "Ha Hdata").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      array_new_jump. by iApply (wps_array_drop_data with "Ha Hnext").
  Qed.
End Destructor.
