From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import GCMalloc Payload.

Local Open Scope Z_scope.

Definition ssize_add (lhs : expr) (rhs : expr) := (lhs +{IntOp i64, IntOp i64} rhs)%E.
Definition ssize_overflow (lhs : expr) (rhs : expr) :=
  (lhs >{IntOp i64, IntOp i64, i32}
    ((i2v (max_int i64) i64) -{IntOp i64, IntOp i64} rhs))%E.

Section Sum.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (Φ : val -> iProp Σ).

  Lemma wp_ssize_add lhs rhs (P Q : iProp Σ) n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    reads_size P lhs (Z.of_nat n) -∗ reads_size Q rhs (Z.of_nat m) -∗ P -∗ Q -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
      P -∗ Q -∗ Φ v) -∗
    WP ssize_add lhs rhs {{ Φ }}.
  Proof.
    iIntros (Hbound) "#Hleft #Hright Hp Hq Hnext". rewrite /ssize_add. iApply wp_left_operand.
    iApply ("Hleft" with "Hp"). iIntros (v Hv) "Hp". iApply wp_right_operand.
    iApply ("Hright" with "Hq"). iIntros (w Hw) "Hq".
    iApply (wp_int_arithop _ _ _ _ _ _ (Z.of_nat (n + m))); [exact Hv|exact Hw| | |].
    - by rewrite Nat2Z.inj_add.
    - change (-2^63 ≤ Z.of_nat (n + m) ≤ max_int i64). lia.
    - iIntros (r Hr). iNext. iApply ("Hnext" with "[] Hp Hq"). by rewrite (val_to_of_Z _ _ _ _ Hr).
  Qed.

  Lemma wp_ssize_overflow lhs rhs (P Q : iProp Σ) n m Φ :
    reads_size P lhs (Z.of_nat n) -∗ reads_size Q rhs (Z.of_nat m) -∗ P -∗ Q -∗
    (P -∗ Q -∗
      Φ (i2v (bool_to_Z (bool_decide (Z.of_nat (n + m) > max_int i64))) i32)) -∗
    WP ssize_overflow lhs rhs {{ Φ }}.
  Proof.
    iIntros "#Hleft #Hright Hp Hq Hnext". rewrite /ssize_overflow. iApply wp_left_operand.
    iApply ("Hleft" with "Hp"). iIntros (v Hv) "Hp". iApply wp_right_operand.
    iApply wp_right_operand. iApply ("Hright" with "Hq"). iIntros (w Hw) "Hq".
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
