From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps LongWord GenericBounds GCMalloc
  ListGrowth ListExtendSpace.

Local Open Scope Z_scope.

(* list_preallocate_exact first computes size+1 in Py_ssize_t, then
   masks the low bit in size_t and converts the result back. *)
Definition exact_mask := Z.land (Z.ones 64) (Z.lnot (Z.ones 1)).

Lemma exact_bits n :
  0 < n < max_int i64 -> Z.land (n + 1) exact_mask = exact_slots n.
Proof.
  intros Hn. rewrite /exact_mask Z.land_assoc Z.land_ones; last done.
  rewrite Z.mod_small; last (change (0 < n < 2^63 - 1) in Hn; lia).
  rewrite -Z.sub_land_same_l Z.land_ones; last done.
  change (n + 1 - (n + 1) mod 2 = exact_slots n).
  rewrite /exact_slots. lia.
Qed.

Definition exact_expr (b : loc) :=
  (UnOp (CastOp $ IntOp i64) (IntOp u64)
    ((UnOp (CastOp $ IntOp u64) (IntOp i64)
       ((use{IntOp i64} (Val b)) +{IntOp i64, IntOp i64}
          (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))))
      &{IntOp u64, IntOp u64}
      (UnOp NotIntOp (IntOp u64) (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))))%E.

Definition exact_limit (b : loc) :=
  ((UnOp (CastOp $ IntOp size_t) (IntOp u64)
      (UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} (Val b))))
    >{IntOp size_t, IntOp size_t, i32}
    ((UnOp (CastOp $ IntOp size_t) (IntOp i64) (i2v 9223372036854775807 i64))
      /{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Definition exact_bytes (b : loc) :=
  (UnOp (CastOp $ IntOp u64) (IntOp size_t)
    ((UnOp (CastOp $ IntOp size_t) (IntOp i64) (use{IntOp i64} (Val b)))
      ×{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Section Arithmetic.
  Context `{!refinedcG Σ}.

  Lemma wp_exact_expr b v n (Φ : val -> iProp Σ) :
    has_layout_loc b (it_layout i64) -> val_to_Z v i64 = Some n -> 0 < n < max_int i64 ->
    b ↦ v -∗ (∀ u, ⌜val_to_Z u i64 = Some (exact_slots n)⌝ -∗ b ↦ v -∗ Φ u) -∗
    WP exact_expr b {{ Φ }}.
  Proof.
    iIntros (Hb Hv Hn) "Hb HΦ".
    have Hsum : n+1 ∈ i64.
    { change (-2^63 ≤ n+1 ≤ 2^63-1). change (0 < n < 2^63-1) in Hn. lia. }
    have Hu : n+1 ∈ u64.
    { change (0 ≤ n+1 ≤ 2^64-1). change (0 < n < 2^63-1) in Hn. lia. }
    have Hrng : exact_slots n ∈ i64.
    { have Hs := exact_slots_bounds n. change (-2^63 ≤ exact_slots n ≤ 2^63-1).
      change (0 < n < 2^63-1) in Hn. lia. }
    rewrite /exact_expr. iApply wp_operand. iApply wp_left_operand. iApply wp_operand.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n+1)); [done|done|done|done|].
    iIntros (v' Hv'). iNext.
    iApply (wp_integer_cast _ _ (n+1)); [by eapply val_to_of_Z|done|].
    iIntros (u Hu'). iApply wp_right_operand. iApply wp_operand.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_unsigned_complement _ 1 (i2v exact_mask u64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (n+1) exact_mask (Z.land (n+1) exact_mask));
      [done|done|done|done|].
    iIntros (r Hr). iNext. rewrite (exact_bits _ Hn) in Hr.
    iApply (wp_integer_cast _ _ (exact_slots n)); [by eapply val_to_of_Z|done|].
    iIntros (w Hw). by iApply ("HΦ" with "[] Hb").
  Qed.

  Lemma wp_exact_limit c u m (Φ : val -> iProp Σ) :
    has_layout_loc c (it_layout i64) -> val_to_Z u i64 = Some m -> m ∈ u64 ->
    c ↦ u -∗ (c ↦ u -∗ Φ (i2v (bool_to_Z (bool_decide (m > max_int i64 / 8))) i32)) -∗
    WP exact_limit c {{ Φ }}.
  Proof.
    iIntros (Hc Hu Hrange) "Hc HΦ". rewrite /exact_limit.
    iApply wp_left_operand. iApply wp_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply (wp_integer_cast _ _ m); [done|done|].
    iIntros (t Ht). iApply (wp_integer_cast _ _ m); [done|done|].
    iIntros (v Hv). iApply wp_right_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) size_t) (max_int i64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 8 (max_int i64 / 8)); [done|done|done|done|].
    iIntros (limit Hl). iNext.
    iApply (wp_int_gt _ _ _ m (max_int i64 / 8)); [done|by eapply val_to_of_Z|].
    iNext. by iApply ("HΦ" with "Hc").
  Qed.

  Lemma wp_exact_bytes c u m (Φ : val -> iProp Σ) :
    has_layout_loc c (it_layout i64) -> val_to_Z u i64 = Some m -> m ∈ u64 -> m * 8 ∈ u64 ->
    c ↦ u -∗ (∀ v, ⌜val_to_Z v u64 = Some (m * 8)%Z⌝ -∗ c ↦ u -∗ Φ v) -∗
    WP exact_bytes c {{ Φ }}.
  Proof.
    iIntros (Hc Hu Hrange Hm) "Hc HΦ". rewrite /exact_bytes.
    iApply wp_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply (wp_integer_cast _ _ m); [done|done|].
    iIntros (v Hv). iApply (wp_int_arithop _ _ _ _ m 8 (m * 8)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ (m * 8)); [by eapply val_to_of_Z|done|].
    iIntros (w Hw). by iApply ("HΦ" with "[] Hc").
  Qed.
End Arithmetic.
