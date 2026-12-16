From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import GCMalloc ByteArrayConcatLength.

Local Open Scope Z_scope.

Definition ac_plus p q := ((ac_read p) +{IntOp i64, IntOp i64} (ac_read q))%E.
Definition ac_overflow p q :=
  ((ac_read p) >{IntOp i64, IntOp i64, i32}
    ((i2v (max_int i64) i64) -{IntOp i64, IntOp i64} (ac_read q)))%E.

Section Sum.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (Φ : val -> iProp Σ).

  Lemma wp_ac_plus p q n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
      ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗ Φ v) -∗
    WP ac_plus p q {{ Φ }}.
  Proof.
    iIntros (Hbound) "Hp Hq Hnext". rewrite /ac_plus. iApply wp_left_operand.
    iApply (wp_ac_length with "Hp"). iIntros (v Hv) "Hp". iApply wp_right_operand.
    iApply (wp_ac_length with "Hq"). iIntros (w Hw) "Hq".
    iApply (wp_int_arithop _ _ _ _ _ _ (Z.of_nat (n + m))); [exact Hv|exact Hw| | |].
    - by rewrite Nat2Z.inj_add.
    - change (-2^63 ≤ Z.of_nat (n + m) ≤ max_int i64). lia.
    - iIntros (r Hr). iNext. iApply ("Hnext" with "[] Hp Hq"). by rewrite (val_to_of_Z _ _ _ _ Hr).
  Qed.

  Lemma wp_ac_overflow p q n m Φ :
    ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗
    (ac_length p (Z.of_nat n) -∗ ac_length q (Z.of_nat m) -∗
      Φ (i2v (bool_to_Z (bool_decide (Z.of_nat (n + m) > max_int i64))) i32)) -∗
    WP ac_overflow p q {{ Φ }}.
  Proof.
    iIntros "Hp Hq Hnext". rewrite /ac_overflow. iApply wp_left_operand.
    iApply (wp_ac_length with "Hp"). iIntros (v Hv) "Hp". iApply wp_right_operand.
    iApply wp_right_operand. iApply (wp_ac_length with "Hq"). iIntros (w Hw) "Hq".
    have Hrange : max_int i64 - Z.of_nat m ∈ i64.
    { have Hsize := val_to_Z_in_range _ _ _ Hw.
      change (-2^63 ≤ Z.of_nat m ≤ max_int i64) in Hsize.
      change (-2^63 ≤ max_int i64 - Z.of_nat m ≤ max_int i64). lia. }
    iApply (wp_int_arithop _ _ _ _ (max_int i64) _ (max_int i64 - Z.of_nat m));
      [done|exact Hw|done|exact Hrange|].
    iIntros (r Hr). iNext. iApply (wp_int_gt _ _ _ _ _ _ Hv (val_to_of_Z _ _ _ _ Hr)). iNext.
    iSpecialize ("Hnext" with "Hp Hq"). repeat case_bool_decide; done || lia.
  Qed.
End Sum.
