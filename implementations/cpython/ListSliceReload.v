From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListShiftOps IndexBounds.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Reload.
  Context `{!refinedcG Σ}.

  Lemma wps_recycle_test e f l i Φ :
    number (sv_index l) i -∗
    (number (sv_index l) i -∗
      WPs Goto (if bool_decide (i >= 0) then "#11" else "#12") {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#10" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros "Hk Hnext". iDestruct "Hk" as (v [Hk Hv]) "Hk".
    locked_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_ge _ _ _ i 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (i >= 0)); iApply ("Hnext" with "[Hk]"); iExists v; by iFrame.
  Qed.

  (* The reallocator may have moved the table. Discard the stale local
     before loading the new one. With a NULL replacement the first loop
     has no iterations and the second starts at norig - 1 = 0. *)
  Lemma wps_delete_reload e f l p fresh Φ :
    slice_layout f -> sf_self f ↦ val_of_loc p -∗ list_items p fresh -∗
    sv_item l ↦|void*| -∗ sv_index l ↦|it_layout i64| -∗
    number (sv_count l) 0 -∗ number (sv_original l) 1 -∗
    (sf_self f ↦ val_of_loc p -∗ list_items p fresh -∗ sv_item l ↦|void*| -∗
      number (sv_index l) 0 -∗ number (sv_count l) 0 -∗ number (sv_original l) 1 -∗
      WPs Goto "#11" {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#19" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros ([Ha _]) "Ha Hitems Ht Hk Hn Ho Hnext".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_items _ _ _ fresh with "Hself") as "#Harray".
    locked_jump. locked_jump. wps_bind.
    iApply ("Harray" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
    iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
    iIntros (Ht) "Ht". iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    locked_jump. wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hk"); first done.
    iIntros (Hk) "Hk". locked_jump. wps_bind. iApply wp_left_operand.
    have Hzero : val_to_Z (i2v 0 i64) i64 = Some 0 by done.
    iApply (wp_int_local _ _ _ _ _ Hk Hzero with "Hk"). iIntros "Hk".
    iDestruct "Hn" as (nv [Hn Hnv]) "Hn". iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hnv with "Hn"). iIntros "Hn".
    iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. locked_jump. wps_bind.
    iApply (wp_previous_index _ 1 _ ltac:(lia) with "Ho"). iIntros (u Hu) "Ho".
    iPoseProof (forget_int _ _ _ _ Hk Hzero with "Hk") as "Hk".
    iApply (wps_store _ _ _ (IntOp i64) with "Hk"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (Hk') "Hk".
    iApply (wps_recycle_test _ _ _ 0 with "[Hk]"); first by iExists u; iFrame.
    iIntros "Hk". iApply ("Hnext" with "Ha Hitems Ht Hk [Hn] Ho"). iExists nv. by iFrame.
  Qed.
End Reload.
