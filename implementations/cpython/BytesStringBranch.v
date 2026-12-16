From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary StringBuffers.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell BytesNewFrame BytesNewRow
  CStringLength BytesStringFrame BytesStringScan.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition string_size_branch n :=
  if decide (n = 0%nat) then "#6" else if decide (n = 1%nat) then "#8" else "#2".

Section Branch.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Theorem wp_bytes_string_branch d api scan src q bs Φ :
    byte0 ∉ bs -> Z.of_nat (length bs) ≤ bytes_limit ->
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    src ↦{q} terminated bs -∗
    (∀ a b c, pointer_word a src -∗ integer_field b u64 (Z.of_nat (length bs)) -∗
      c ↦|void*| -∗ src ↦{q} terminated bs -∗
      WPs Goto (string_size_branch (length bs))
        {{ bytes_string_blocks d scan a b c, bytes_string_post a b c Φ }}) -∗
    WP call_ptr api src {{ Φ }}.
  Proof.
    iIntros (Hno Hlimit) "Hfn Hscan Hsrc Hnext".
    iApply (wp_bytes_string_scan _ _ _ _ _ _ _ Hno with "Hfn Hscan Hsrc").
    rewrite bool_decide_false; last lia. iIntros "Hsrc". iIntros (a b c) "Ha Hb Hc".
    bytes_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ _ 0 _ Hv); first done. iNext.
    rewrite /string_size_branch. case_decide.
    - rewrite bool_decide_true; last lia. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "Ha Hb Hc Hsrc").
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      bytes_new_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_read_integer with "Hb"). iIntros (u Hu) "Hb". iApply wp_right_operand.
      iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ _ 1 _ Hu); first done. iNext.
      case_decide.
      + rewrite bool_decide_true; last lia. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        by iApply ("Hnext" with "Ha Hb Hc Hsrc").
      + rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        bytes_new_jump. by iApply ("Hnext" with "Ha Hb Hc Hsrc").
  Qed.
End Branch.
