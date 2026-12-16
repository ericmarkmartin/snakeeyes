From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells ByteArrayViewCode ByteArrayView
  ByteArrayExports GCMalloc UnicodeSized.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Guard.
  Context `{!refinedcG Σ}.

  (* The error branch gives the caller back the export count before
     running the diagnostic, so it does not presume absence of reentry. *)
  Theorem wp__canresize api exc busy set p n (Φ : val -> iProp Σ) :
    fntbl_entry api (impl__canresize exc busy set) -∗ array_exports p n -∗
    (array_exports p n -∗ if decide (n > 0)
      then WP text_set set exc busy {{ _, Φ (i2v 0 i32) }} else Φ (i2v 1 i32)) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcount Hnext".
    iApply (wp_pointer_blocks "self" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". bytearray_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_array_exports a p n with "[$Ha] Hcount"); first done.
    iIntros (v Hv) "Ha Hcount". iPoseProof (forget_word with "Ha") as "Ha".
    iSpecialize ("Hnext" with "Hcount"). iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n > 0)) as [Hpos|Hnonpos].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      bytearray_jump. wps_bind. iApply (wp_wand with "Hnext"). iIntros (u) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      bytearray_jump. bytearray_jump. iApply wps_return. by iFrame.
  Qed.
End Guard.
