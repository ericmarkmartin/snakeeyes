From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IntegerCell Payload GCMalloc TruthOps UCS4Room.

Local Open Scope Z_scope.

Definition ucs_limit := max_int i64 / 4.

Lemma ucs_limit_iff n : n ≤ ucs_limit <-> 4 * n ≤ max_int i64.
Proof. rewrite /ucs_limit. lia. Qed.

Definition four_byte_overflow (count : expr) :=
  ((UnOp (CastOp (IntOp size_t)) (IntOp u64)
      (UnOp (CastOp (IntOp u64)) (IntOp i64) count))
     >{IntOp size_t, IntOp size_t, i32}
    ((UnOp (CastOp (IntOp size_t)) (IntOp i64) (i2v (max_int i64) i64))
      /{IntOp size_t, IntOp size_t} (i2v 4 size_t)))%E.

Definition four_byte_extent (count : expr) :=
  (UnOp (CastOp (IntOp u64)) (IntOp size_t)
     ((UnOp (CastOp (IntOp size_t)) (IntOp i64) count)
         ×{IntOp size_t, IntOp size_t} (i2v 4 size_t)))%E.

Definition ucs_overflow (a : loc) := four_byte_overflow (use{IntOp i64} (Val a))%E.
Definition ucs_bytes (a : loc) := four_byte_extent (use{IntOp i64} (Val a))%E.

Section Arithmetic.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_four_byte_overflow count P n Φ :
    0 ≤ n -> reads_size P count n -∗ P -∗
    (P -∗ Φ (i2v (bool_to_Z (bool_decide (n > ucs_limit))) i32)) -∗
    WP four_byte_overflow count {{ Φ }}.
  Proof.
    iIntros (Hpos) "#Hread Ha Hnext". rewrite /four_byte_overflow.
    iApply wp_left_operand. iApply wp_operand. iApply wp_operand.
    iApply ("Hread" with "Ha"). iIntros (v Hv) "Ha".
    have Hrange : n ∈ u64.
    { have Hn := val_to_Z_in_range _ _ _ Hv. change (-2^63 ≤ n ≤ 2^63-1) in Hn.
      change (0 ≤ n ≤ 2^64-1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hrange). iIntros (t Ht).
    iApply (wp_integer_cast _ _ _ _ _ Ht Hrange). iIntros (u Hu).
    iApply wp_right_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) size_t) (max_int i64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 4 ucs_limit); [done|done|done|done|].
    iIntros (bound Hb). iNext.
    iApply (wp_int_gt _ _ _ n ucs_limit); [done|by eapply val_to_of_Z|]. iNext.
    by iApply "Hnext".
  Qed.

  (* The allocation branch uses PY_SSIZE_T_MAX/4. The memcpy branch
     already owns the destination, whose bounds justify the product. *)
  Lemma ucs_room_range p n : ucs_room p n -∗ ⌜(4 * Z.of_nat n)%Z ∈ u64⌝.
  Proof.
    iIntros "H". iDestruct (ucs_bound with "H") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo Hhi].
    iPureIntro. change (1 ≤ p.2) in Hlo.
    have Hmax : max_alloc_end = 18446744073709551614 by vm_compute. rewrite Hmax in Hhi.
    change (0 ≤ 4 * Z.of_nat n ≤ 18446744073709551615). lia.
  Qed.

  Lemma wp_four_byte_extent count P n Φ :
    4 * n ∈ u64 -> reads_size P count n -∗ P -∗
    (∀ v, ⌜val_to_Z v u64 = Some (4 * n)%Z⌝ -∗ P -∗ Φ v) -∗
    WP four_byte_extent count {{ Φ }}.
  Proof.
    iIntros (Hfits) "#Hread Ha Hnext". rewrite /four_byte_extent. iApply wp_operand.
    iApply wp_left_operand. iApply wp_operand.
    iApply ("Hread" with "Ha"). iIntros (v Hv) "Ha".
    have Hn : n ∈ size_t.
    { change (0 ≤ 4 * n ≤ 18446744073709551615) in Hfits.
      change (0 ≤ n ≤ 18446744073709551615). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hn). iIntros (u Hu).
    rewrite Z.mul_comm in Hfits.
    iApply (wp_int_arithop _ _ _ _ n 4 (n * 4)); [done|done|done|done|].
    iIntros (x Hx). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hx) Hfits). iIntros (r Hr).
    rewrite Z.mul_comm in Hr. by iApply ("Hnext" with "[] Ha").
  Qed.
  Lemma reads_ucs_count a n :
    ⊢ reads_size (integer_field a i64 n) (use{IntOp i64} (Val a))%E n.
  Proof. iIntros "!>" (Φ). iApply wp_read_integer. Qed.

  Lemma wp_ucs_overflow a n Φ :
    0 ≤ n -> integer_field a i64 n -∗
    (integer_field a i64 n -∗ Φ (i2v (bool_to_Z (bool_decide (n > ucs_limit))) i32)) -∗
    WP ucs_overflow a {{ Φ }}.
  Proof.
    intros Hpos. iApply (wp_four_byte_overflow _ _ _ _ Hpos with "[]").
    iApply reads_ucs_count.
  Qed.

  Lemma wp_ucs_bytes a n Φ :
    4 * n ∈ u64 -> integer_field a i64 n -∗
    (∀ v, ⌜val_to_Z v u64 = Some (4 * n)%Z⌝ -∗ integer_field a i64 n -∗ Φ v) -∗
    WP ucs_bytes a {{ Φ }}.
  Proof.
    intros Hfits. iApply (wp_four_byte_extent _ _ _ _ Hfits with "[]").
    iApply reads_ucs_count.
  Qed.
End Arithmetic.
