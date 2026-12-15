From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ssize.
From SnakeEyes.CPython Require Import Fields TruthOps BufferMethods ReserveCells
  ListSliceCode ListSliceFrame ListSliceBody.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Start.
  Context `{!refinedcG Σ}.

  Lemma wps_delete_start e f l p iv jv Φ :
    slice_layout f -> slice_args_at f p iv jv -∗ locked_space e l -∗
    (slice_args_at f p iv jv -∗ slice_saved l -∗ slice_result l (-1) -∗
      number (sv_count l) 0 -∗ sv_original l ↦|it_layout i64| -∗
      sv_delta l ↦|it_layout i64| -∗ slice_scratch l -∗
      WPs Goto "#1" {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#0" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros ([_ [_ [_ Hd]]]) "(Ha & Hb & Hc & Hd) Hlocals Hnext".
    iDestruct "Hlocals" as
      "(Hr & Hit & Hfast & Hs & Hdelta & Hvitem & Hstack & Horig & Hw & Htail & Hbuf & Hn & Hk & _)".
    locked_jump. wps_bind. rewrite /AddrOf. iApply @wp_value.
    iApply (wps_store _ _ _ PtrOp with "Hbuf"); first apply val_of_loc_n_length.
    iIntros (Hbuf) "Hbuf". wps_bind.
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hvitem"); first apply val_of_loc_n_length.
    iIntros (Hvitem) "Hvitem". wps_bind.
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hfast"); first apply val_of_loc_n_length.
    iIntros (Hfast) "Hfast". wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first done.
    iIntros (Hr) "Hr". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
    rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. locked_jump. wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first done.
    iIntros (Hn) "Hn".
    iPoseProof (forget_pointer _ _ Hvitem with "Hvitem") as "Hvitem".
    iApply ("Hnext" with "[$Ha $Hb $Hc $Hd] [Hbuf Hfast Hvitem Hw] [Hr] [Hn] Horig Hdelta
      [$Hit $Hs $Hstack $Htail $Hk]").
    - by iFrame.
    - by iFrame.
    - iExists (i2v 0 i64). by iFrame.
  Qed.
End Start.
