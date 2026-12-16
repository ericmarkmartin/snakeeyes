From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell GCMalloc TruthOps BytesNewRow.

Local Open Scope Z_scope.

Definition bytes_overhead :=
  ((i2v 32 u64) +{IntOp u64, IntOp u64}
    (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32)))%E.

Definition bytes_unsigned (a : loc) :=
  (UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val a)))%E.

Definition bytes_limit_test (size : expr) :=
  (size >{IntOp u64, IntOp u64, i32}
    ((UnOp (CastOp (IntOp u64)) (IntOp i64) (i2v (max_int i64) i64))
      -{IntOp u64, IntOp u64} bytes_overhead))%E.

Definition bytes_extent_expr (size : expr) :=
  (bytes_overhead +{IntOp u64, IntOp u64} size)%E.

Definition bytes_too_many a := bytes_limit_test (bytes_unsigned a).
Definition bytes_amount a := bytes_extent_expr (bytes_unsigned a).

Section Amount.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_bytes_overhead Φ :
    (∀ v, ⌜val_to_Z v u64 = Some 33⌝ -∗ Φ v) -∗ WP bytes_overhead {{ Φ }}.
  Proof.
    iIntros "Hnext". rewrite /bytes_overhead. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 32 1 33); [done|done|done|done|].
    iIntros (v Hv). iNext. iApply "Hnext". by rewrite (val_to_of_Z _ _ _ _ Hv).
  Qed.

  Lemma wp_bytes_unsigned a n Φ :
    integer_field a i64 (Z.of_nat n) -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat n)⌝ -∗ integer_field a i64 (Z.of_nat n) -∗ Φ v) -∗
    WP bytes_unsigned a {{ Φ }}.
  Proof.
    iIntros "Ha Hnext". rewrite /bytes_unsigned. iApply wp_operand.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    have Hrange : Z.of_nat n ∈ u64.
    { have Hsize := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ Z.of_nat n ≤ 2^63-1) in Hsize.
      change (0 ≤ Z.of_nat n ≤ 2^64-1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hrange). iIntros (u Hu).
    by iApply ("Hnext" with "[] Ha").
  Qed.

  (* The counted constructor casts its signed input. The terminated
     constructor uses an unsigned strlen result. The two execute the
     same limit test and add the same allocation overhead. *)
  Lemma wp_bytes_limit_test size n Φ :
    WP size {{ v, ⌜val_to_Z v u64 = Some (Z.of_nat n)⌝ ∗
      Φ (i2v (bool_to_Z (bool_decide (Z.of_nat n > bytes_limit))) i32) }} -∗
    WP bytes_limit_test size {{ Φ }}.
  Proof.
    iIntros "Hsize". rewrite /bytes_limit_test. iApply wp_left_operand.
    iApply (wp_wand with "Hsize"). iIntros (v) "[%Hv Hnext]".
    iApply wp_right_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_bytes_overhead. iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 33 bytes_limit); [done|done|done|done|].
    iIntros (limit Hlimit). iNext.
    iApply (wp_int_gt _ _ _ _ _ _ Hv (val_to_of_Z _ _ _ _ Hlimit)). by iNext.
  Qed.

  Lemma wp_bytes_extent_expr size n Φ :
    Z.of_nat n ≤ bytes_limit ->
    WP size {{ u, ⌜val_to_Z u u64 = Some (Z.of_nat n)⌝ ∗
      (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat (bytes_extent n))⌝ -∗ Φ v) }} -∗
    WP bytes_extent_expr size {{ Φ }}.
  Proof.
    iIntros (Hlimit) "Hsize". rewrite /bytes_extent_expr bytes_extent_Z.
    iApply wp_left_operand. iApply wp_bytes_overhead. iIntros (v Hv).
    iApply wp_right_operand. iApply (wp_wand with "Hsize"). iIntros (u) "[%Hu Hnext]".
    have Hrange : 33 + Z.of_nat n ∈ u64.
    { change (Z.of_nat n ≤ 9223372036854775807 - 33) in Hlimit.
      change (0 ≤ 33 + Z.of_nat n ≤ 2^64-1). lia. }
    iApply (wp_int_arithop _ _ _ _ 33 (Z.of_nat n) (33 + Z.of_nat n)); [done|done|done|done|].
    iIntros (z Hz). iNext. iApply "Hnext". by rewrite (val_to_of_Z _ _ _ _ Hz).
  Qed.

  Lemma wp_bytes_too_many a n Φ :
    integer_field a i64 (Z.of_nat n) -∗
    (integer_field a i64 (Z.of_nat n) -∗
      Φ (i2v (bool_to_Z (bool_decide (Z.of_nat n > bytes_limit))) i32)) -∗
    WP bytes_too_many a {{ Φ }}.
  Proof.
    iIntros "Ha Hnext". iApply (wp_bytes_limit_test _ n).
    iApply (wp_bytes_unsigned with "Ha"). iIntros (v Hv) "Ha".
    iSplit; first done. by iApply "Hnext".
  Qed.

  Lemma wp_bytes_amount a n Φ :
    Z.of_nat n ≤ bytes_limit -> integer_field a i64 (Z.of_nat n) -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat (bytes_extent n))⌝ -∗
      integer_field a i64 (Z.of_nat n) -∗ Φ v) -∗
    WP bytes_amount a {{ Φ }}.
  Proof.
    iIntros (Hlimit) "Ha Hnext". iApply (wp_bytes_extent_expr _ _ _ Hlimit).
    iApply (wp_bytes_unsigned with "Ha"). iIntros (v Hv) "Ha".
    iSplit; first done. iIntros (u Hu). by iApply ("Hnext" with "[] Ha").
  Qed.
End Amount.
