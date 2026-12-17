From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import TruthOps IntegerCell UnicodeTailFrame UnicodeTailPoints
  UnicodeTailLoad UnicodeTailRead UnicodeTailPair.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Step.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_ut_guard e f k last Φ :
    integer_field (ut_index f) i64 k -∗ integer_field (ut_last f) i64 last -∗
    (integer_field (ut_index f) i64 k -∗ integer_field (ut_last f) i64 last -∗
      WPs Goto (if bool_decide (k < last) then "#11" else "#12") {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#10" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros "Hk Hlast Hnext". ut_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iApply wp_right_operand. iApply (wp_read_integer with "Hlast"). iIntros (w Hw) "Hlast".
    iApply (wp_order _ _ _ _ _ false _ Hv Hw). iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    iSpecialize ("Hnext" with "Hk Hlast"). by destruct (bool_decide (k < last)).
  Qed.

  Lemma wps_ut_next e f k Φ :
    k+1 ∈ i64 ->
    integer_field (ut_index f) i64 k -∗
    (integer_field (ut_index f) i64 (k+1) -∗ WPs Goto "#10" {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#15" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros (Hstep) "Hk Hnext". ut_jump. ut_jump. ut_jump. wps_bind.
    iApply wp_left_operand. iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iApply wp_right_operand. iApply (wp_integer_cast _ _ 1); [done|done|]. iIntros (w Hw).
    iApply (wp_int_arithop _ _ _ _ k 1 (k+1)); [done|done|done|done|]. iIntros (r Hr). iNext.
    iDestruct (forget_integer with "Hk") as "Hk".
    iApply (wps_set_integer _ _ _ (k+1) with "Hk Hnext"). by rewrite (val_to_of_Z _ _ _ _ Hr).
  Qed.

  Lemma wps_ut_different e f p q x y s t off k a b P Φ :
    character_count s ≤ max_int i64 -> ut_window s t off -> 0 ≤ k < character_count t ->
    s !! Z.to_nat (off + k) = Some a -> t !! Z.to_nat k = Some b ->
    ut_readable e p x s P -∗ ut_readable e q y t P -∗
    ut_sides f p q x y -∗ ut_address f (ut_index f) off k -∗ P -∗
    (ut_sides f p q x y -∗ ut_address f (ut_index f) off k -∗ P -∗
      WPs Goto (if bool_decide (a ≠ b) then "#14" else "#15") {{ ut_blocks e f, Φ }}) -∗
    WPs Goto "#11" {{ ut_blocks e f, Φ }}.
  Proof.
    iIntros (Hmax Hwin Hk Ha Hb) "Hx Hy Hsides Haddr HP Hnext".
    iPoseProof (ut_read_pair e f p q x y s t off k a b P (ut_address f (ut_index f) off k)
      false (ut_add f (ut_index f)) (ut_at (ut_index f)) Hwin Hk Ha Hb
      with "Hx Hy [] []") as "#Htest".
    { iApply ut_index_address. exact (ut_offset_fits _ _ _ _ Hmax Hwin Hk). }
    { iApply ut_index_value. }
    ut_jump. wps_bind. iApply ("Htest" with "[$Hsides $HP $Haddr]").
    iIntros (v Hv) "(Hsides & HP & Haddr)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). iSpecialize ("Hnext" with "Hsides Haddr HP").
    rewrite /ut_same. by destruct (bool_decide (a ≠ b)).
  Qed.
End Step.
