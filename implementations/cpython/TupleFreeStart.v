From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch.
From SnakeEyes.CPython Require Import Payload Countdown TupleFreeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Lemma wps_drop_init P len i n s blocks Φ :
    0 ≤ n -> reads_size P len n -∗ P -∗ i ↦|it_layout i64| -∗
    (P -∗ number i (n - 1) -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (Val i <-{IntOp i64} len;
      Val i <-{IntOp i64} (use{IntOp i64} (Val i)) -{IntOp i64, IntOp i64}
        (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hn) "#Hsize HP Hi Hnext". wps_bind.
    iApply ("Hsize" with "HP"). iIntros (v Hv) "HP".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hi) "Hi".
    iApply (wps_index_predecrement _ _ _ _ _ _ Hi Hv Hn with "Hi").
    iIntros (u Hu) "Hi". iApply ("Hnext" with "HP [Hi]"). iExists u. by iFrame.
  Qed.

  Lemma wps_drop_untrack e f p n S P Φ :
    has_layout_loc (df_op f) void* -> 0 < n ->
    reads_size (df_op f ↦ val_of_loc p ∗ S) (size_call_expr (td_size e) (df_op f)) n -∗
    df_op f ↦ val_of_loc p -∗ S -∗ WP call_ptr (td_untrack e) p {{ _, P }} -∗
    (df_op f ↦ val_of_loc p -∗ S -∗ P -∗ WPs Goto "#3" {{ drop_blocks e f, Φ }}) -∗
    WPs Goto "#0" {{ drop_blocks e f, Φ }}.
  Proof.
    iIntros (Ha Hn) "#Hsize Ha HS Hcall Hnext".
    drop_jump. wps_bind. iApply wp_left_operand.
    iApply ("Hsize" with "[$Ha $HS]"). iIntros (v Hv) "[Ha HS]".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    drop_jump. drop_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "HP".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "Ha HS HP").
  Qed.
End Drop.
