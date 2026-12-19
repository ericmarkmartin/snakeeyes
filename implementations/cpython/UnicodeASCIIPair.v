From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell SequenceCheck UnicodeOrder
  UnicodeASCIIFrame UnicodeASCIIRight.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Compare.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  (* CPython rereads the same octet in the conditional expression
     after finding a mismatch. Neither operand can be released yet. *)
  Lemma wps_uca_return e a b f q β bs i c y Φ :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some y ->
    integer_field (f "chr") u32 c -∗ uca_right b (f "i") q β bs i -∗
    (integer_field (f "chr") u32 c -∗ uca_right b (f "i") q β bs i -∗
      Φ (i2v (uo_score c (byte_val y)) i32)) -∗
    WPs Goto "#25" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hi Hlookup) "Hc HR Hnext". uca_go. wps_bind.
    set test := ((use{IntOp u32} (Val (f "chr"))) <{IntOp u32, IntOp u32, i32}
      uca_promoted b (f "i") true)%E.
    fold test. iPoseProof (read_uca_promoted b (f "i") q β bs i y true Hi Hlookup) as "#Hget".
    wp_bind. subst test. iApply wp_left_operand.
    iApply (wp_read_integer with "Hc"). iIntros (v Hv) "Hc".
    iApply wp_right_operand. iApply ("Hget" with "HR"). iIntros (w Hw) "HR".
    iApply (wp_int_lt _ _ _ _ _ _ Hv Hw). iNext.
    iEval (rewrite /uo_score) in "Hnext". destruct (bool_decide (c < byte_val y)).
    - iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. iApply wps_return. by iApply ("Hnext" with "Hc HR").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      iApply wps_return. by iApply ("Hnext" with "Hc HR").
  Qed.

  Lemma wps_uca_pair e a b f q β bs i c y Φ :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some y ->
    integer_field (f "chr") u32 c -∗ uca_right b (f "i") q β bs i -∗
    (integer_field (f "chr") u32 c -∗ uca_right b (f "i") q β bs i -∗
      if bool_decide (c ≠ byte_val y) then Φ (i2v (uo_score c (byte_val y)) i32)
      else WPs Goto "__cerb_continue0" {{ uca_blocks e a b f, Φ }}) -∗
    WPs Goto "#28" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hi Hlookup) "Hc HR Hnext".
    iPoseProof (read_uca_promoted b (f "i") q β bs i y true Hi Hlookup) as "#Hget".
    uca_go. uca_go. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hc"). iIntros (v Hv) "Hc".
    iApply wp_right_operand. iApply ("Hget" with "HR"). iIntros (w Hw) "HR".
    iApply (wp_int_ne _ _ _ _ _ _ Hv Hw). iNext.
    destruct (bool_decide (c ≠ byte_val y)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_uca_return _ _ _ _ _ _ _ _ _ _ _ Hi Hlookup with "Hc HR Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. uca_go. uca_go.
      by iApply ("Hnext" with "Hc HR").
  Qed.
End Compare.
