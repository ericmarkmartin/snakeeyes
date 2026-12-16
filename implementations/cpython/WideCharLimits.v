From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import GCMalloc IntegerCell WideCharFrame WideCharCall WideCharRow.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Limits.
  Context `{!refinedcG Σ}.

  (* A spare element permits the extra write, leaving the result at the
     source length. Otherwise the return value and copy length coincide. *)
  Lemma wps_wa_limits e f s cap Φ :
    0 ≤ cap -> character_count s < max_int i64 ->
    integer_field (wa_x f) i64 cap -∗ integer_field (wa_y f) i64 (character_count s) -∗
    (integer_field (wa_x f) i64 (character_count (writes cap s)) -∗
      integer_field (wa_y f) i64 (copied cap s) -∗
      WPs Goto "#4" {{ wa_blocks e f false, wa_post f false Φ }}) -∗
    WPs Goto "#3" {{ wa_blocks e f false, wa_post f false Φ }}.
  Proof.
    iIntros (Hcap Hbound) "Hx Hy Hnext".
    wide_jump. wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hx").
    iIntros (v Hv) "Hx". iApply wp_right_operand. iApply (wp_read_integer with "Hy").
    iIntros (u Hu) "Hy". iApply (wp_int_gt _ _ _ cap (character_count s)); [done|done|]. iNext.
    rewrite (writes_length _ _ Hcap) /copied. case_bool_decide as Hgt.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. wide_jump. wps_bind.
      iApply (wp_wchar_count _ _ _ Hbound with "Hy"). iIntros (w Hw) "Hy".
      iDestruct (forget_integer with "Hx") as "Hx".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hw with "Hx"). iIntros "Hx".
      rewrite !Z.min_r; try lia. by iApply ("Hnext" with "Hx Hy").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. wide_jump. wps_bind.
      iApply (wp_read_integer with "Hx"). iIntros (w Hw) "Hx".
      iDestruct (forget_integer with "Hy") as "Hy".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hw with "Hy"). iIntros "Hy".
      rewrite !Z.min_l; try lia. by iApply ("Hnext" with "Hx Hy").
  Qed.
End Limits.
