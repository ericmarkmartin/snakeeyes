From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import IntegerCell SequenceCheck TruthOps UnicodeOrder UnicodeASCIIFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uca_if_cmp (f : var_name -> loc) :=
  (if{IntOp i32, Some "#2"}: (use{IntOp i32} (Val (f "cmp"))) !={IntOp i32, IntOp i32, i32} (i2v 0 i32)
    then Goto "#9" else Goto "#12")%E.

Section Decide.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Lemma wps_uca_lengths e a b f n m Φ :
    integer_field (f "len1") u64 n -∗ integer_field (f "len2") u64 m -∗
    (f "len1" ↦|it_layout u64| -∗ f "len2" ↦|it_layout u64| -∗
      Φ (i2v (uo_balance n m) i32)) -∗
    WPs Goto "#2" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros "Hn Hm Hnext". uca_go. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply (wp_read_integer with "Hm"). iIntros (w Hw) "Hm".
    iApply (wp_order _ _ _ _ _ true _ Hv Hw). iNext.
    iEval (rewrite /uo_balance /uo_score) in "Hnext".
    destruct (bool_decide (n > m)) eqn:Hgt.
    - apply bool_decide_eq_true_1 in Hgt. rewrite !bool_decide_false; try lia.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. uca_go. iApply wps_return.
      iApply ("Hnext" with "[Hn] [Hm]"); by iApply forget_integer.
    - apply bool_decide_eq_false_1 in Hgt. iApply (wps_if _ _ _ _ _ _ _ 0); first done. uca_go. uca_go.
      wps_bind. iApply wp_left_operand.
      iApply (wp_read_integer with "Hn"). iIntros (x Hx) "Hn".
      iApply wp_right_operand. iApply (wp_read_integer with "Hm"). iIntros (y Hy) "Hm".
      iApply (wp_int_lt _ _ _ _ _ _ Hx Hy). iNext.
      iDestruct (forget_integer with "Hn") as "Hn". iDestruct (forget_integer with "Hm") as "Hm".
      destruct (bool_decide (n < m)) eqn:Hlt.
      + apply bool_decide_eq_true_1 in Hlt. rewrite bool_decide_false; last lia.
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. uca_go.
        wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return. by iApply ("Hnext" with "Hn Hm").
      + apply bool_decide_eq_false_1 in Hlt. rewrite bool_decide_true; last lia.
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. uca_go. uca_go.
        iApply wps_return. by iApply ("Hnext" with "Hn Hm").
  Qed.

  Lemma wps_uca_decide e a b f n m z Φ :
    integer_field (f "len1") u64 n -∗ integer_field (f "len2") u64 m -∗
    integer_field (f "cmp") i32 z -∗
    (f "len1" ↦|it_layout u64| -∗ f "len2" ↦|it_layout u64| -∗ f "cmp" ↦|it_layout i32| -∗
      Φ (i2v (uo_break_tie (Z.sgn z) (uo_balance n m)) i32)) -∗
    WPs uca_if_cmp f {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros "Hn Hm Hz Hnext". rewrite /uca_if_cmp. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hz"). iIntros (v Hv) "Hz".
    iApply (wp_int_ne _ _ _ _ 0 _ Hv); first done. iNext.
    destruct (bool_decide (z ≠ 0)) eqn:Hne.
    - apply bool_decide_eq_true_1 in Hne.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. uca_go.
      wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hz"). iIntros (w Hw) "Hz".
      iApply (wp_int_lt _ _ _ _ 0 _ Hw); first done. iNext.
      iSpecialize ("Hnext" with "[Hn] [Hm] [Hz]"); try by iApply forget_integer.
      destruct (bool_decide (z < 0)) eqn:Hlt.
      + apply bool_decide_eq_true_1 in Hlt. rewrite (proj2 (Z.sgn_neg_iff z) Hlt).
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. uca_go. wps_bind.
        iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. by iApply wps_return.
      + apply bool_decide_eq_false_1 in Hlt. rewrite (proj2 (Z.sgn_pos_iff z) ltac:(lia)).
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. uca_go. by iApply wps_return.
    - apply bool_decide_eq_false_1 in Hne. have -> : z = 0 by lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. uca_go.
      iApply (wps_uca_lengths with "Hn Hm"). iIntros "Hn Hm".
      iApply ("Hnext" with "Hn Hm [Hz]"). by iApply forget_integer.
  Qed.
End Decide.
