From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListShiftOps ListSliceCopy ListSliceReload.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  (* The callback inherits the list after the successful resize. The
     only array access still needed here is to our private stack copy. *)
  Lemma wps_delete_drop e f l y (R : iProp Σ) Φ :
    number (sv_index l) 0 -∗ pointer_word (sv_recycle l) (sv_stack l) -∗
    saved_item (sv_stack l) y -∗ slice_result l (-1) -∗
    WP call_ptr (sl_xdecref e) y {{ _, R }} -∗
    (sv_index l ↦|it_layout i64| -∗ pointer_word (sv_recycle l) (sv_stack l) -∗
      sv_stack l ↦|mk_array_layout void* 8| -∗ slice_result l 0 -∗ R -∗
      WPs Goto "Error" {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#11" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros "Hk [%Ha Ha] [[%Hy Hy] Hstack] [%Hr Hr] Hdrop Hnext".
    iAssert (loc_in_bounds (sv_stack l offset{void*}ₗ 0) 0) as "#B".
    { rewrite offset_loc_0. by iApply (heap_mapsto_loc_in_bounds_0 with "Hy"). }
    locked_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand.
    set target := ((!{PtrOp} (Val (sv_recycle l))) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val (sv_index l))))%E.
    wp_bind. subst target.
    iApply (wp_slot_address _ _ _ _ _ Ha with "B Ha Hk"). iIntros "Ha Hk".
    rewrite offset_loc_0. iApply (wp_ptr_local _ _ _ Hy with "Hy"). iIntros "Hy".
    iApply (wp_cast_loc _ _ y); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdrop"). iIntros (r) "HR".
    iPoseProof ("Hstack" with "Hy") as "Hstack".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    locked_jump. wps_bind. iApply (wp_previous_index _ 0 _ ltac:(lia) with "Hk").
    iIntros (v Hv) "Hk".
    iPoseProof (number_layout with "Hk") as "Hk".
    iApply (wps_store _ _ _ (IntOp i64) with "Hk"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hk) "Hk".
    iApply (wps_recycle_test _ _ _ (-1) with "[Hk]"); first by iExists v; iFrame.
    iIntros "Hk". iPoseProof (number_layout with "Hk") as "Hk".
    locked_jump.
    have Hrv : val_to_Z (i2v (-1) i32) i32 = Some (-1) by done.
    iPoseProof (forget_int _ _ _ _ Hr Hrv with "Hr") as "Hr".
    iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first done.
    iIntros (_) "Hr". by iApply ("Hnext" with "Hk [$Ha] Hstack [$Hr] HR").
  Qed.
End Drop.
