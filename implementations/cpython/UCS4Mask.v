From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IntegerCell GenericBounds TruthOps.

Local Open Scope Z_scope.

Definition unrolled (n : nat) := (n / 4 * 4)%nat.
Definition unroll_mask := Z.land (Z.ones 64) (Z.lnot (Z.ones 2)).

Lemma unrolled_size n : (unrolled n <= n < unrolled n + 4)%nat.
Proof. unfold unrolled. lia. Qed.

Lemma unrolled_bits n :
  Z.of_nat n ∈ i64 -> Z.land (Z.of_nat n) unroll_mask = Z.of_nat (unrolled n).
Proof.
  intros Hn. change (-2^63 ≤ Z.of_nat n ≤ 2^63-1) in Hn.
  rewrite /unroll_mask Z.land_assoc Z.land_ones; last done.
  rewrite Z.mod_small; last lia.
  rewrite -Z.sub_land_same_l Z.land_ones; last done.
  change (Z.of_nat n - Z.of_nat n mod 4 = Z.of_nat (unrolled n)).
  rewrite /unrolled Nat2Z.inj_mul Nat2Z.inj_div. change (Z.of_nat 4) with 4. lia.
Qed.

Definition unroll_expr (k : loc) :=
  ((UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val k)))
   &{IntOp u64, IntOp u64}
   (UnOp NotIntOp (IntOp u64)
     (UnOp (CastOp (IntOp u64)) (IntOp i32)
       ((i2v 4 i32) -{IntOp i32, IntOp i32} (i2v 1 i32)))))%E.

Section Mask.
  Context `{!refinedcG Σ}.

  Lemma wp_unroll_expr k n (Φ : val -> iProp Σ) :
    integer_field k i64 (Z.of_nat n) -∗
    (∀ u, ⌜val_to_Z u u64 = Some (Z.of_nat (unrolled n))⌝ -∗
      integer_field k i64 (Z.of_nat n) -∗ Φ u) -∗
    WP unroll_expr k {{ Φ }}.
  Proof.
    iIntros "Hk Hnext". rewrite /unroll_expr. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    have Hn := val_to_Z_in_range _ _ _ Hv.
    have Hfits : Z.of_nat n ∈ u64.
    { change (-2^63 ≤ Z.of_nat n ≤ 2^63-1) in Hn. change (0 ≤ Z.of_nat n ≤ 2^64-1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hfits). iIntros (x Hx).
    iApply wp_right_operand. iApply wp_operand. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 4 1 3); [done|done|done|done|].
    iIntros (r Hr). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr)); first done. iIntros (u Hu).
    iApply (wp_unsigned_complement _ 3 (i2v unroll_mask u64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (Z.of_nat n) unroll_mask (Z.land (Z.of_nat n) unroll_mask));
      [done|done|done|done|].
    iIntros (w Hw). iNext. iApply ("Hnext" with "[] Hk"). iPureIntro.
    rewrite -(unrolled_bits _ Hn). by eapply val_to_of_Z.
  Qed.
End Mask.
