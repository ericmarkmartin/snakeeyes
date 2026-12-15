From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps GenericBounds.

Local Open Scope Z_scope.

(* The argument x is the requested new length. The pinned allocator
   rounds down to a four-slot multiple after adding 1/8 and six slots. *)
Definition grown_slots (x : Z) := (x + x / 8 + 6) / 4 * 4.
Definition growth_mask := Z.land (Z.ones 64) (Z.lnot (Z.ones 2)).
Definition fits_slots (n : Z) := n ≤ max_int i64 / 8.
Global Instance fits_slots_decision n : Decision (fits_slots n).
Proof. unfold fits_slots. apply _. Defined.

Lemma growth_bits x :
  0 < x ≤ max_int i64 ->
  Z.land (x + (x ≫ 3) + 6) growth_mask = grown_slots x.
Proof.
  intros Hx. rewrite Z.shiftr_div_pow2; last done.
  change (Z.land (x + x / 8 + 6) growth_mask = grown_slots x).
  rewrite /growth_mask Z.land_assoc Z.land_ones; last done.
  rewrite Z.mod_small; last (change (0 < x ≤ 2^63 - 1) in Hx; lia).
  rewrite -Z.sub_land_same_l Z.land_ones; last done.
  change (x + x / 8 + 6 - (x + x / 8 + 6) mod 4 = grown_slots x).
  rewrite /grown_slots. lia.
Qed.

Lemma growth_range x :
  0 < x ≤ max_int i64 ->
  x ∈ u64 ∧ x ≫ 3 ∈ u64 ∧ x + (x ≫ 3) ∈ u64 ∧ x + (x ≫ 3) + 6 ∈ u64 ∧
  grown_slots x ∈ u64 ∧ 3 ≤ grown_slots x - x ≤ max_int i64.
Proof.
  intros Hx. change (0 < x ≤ 2^63 - 1) in Hx.
  rewrite Z.shiftr_div_pow2; last done.
  change (0 ≤ x ≤ 2^64 - 1 ∧ 0 ≤ x / 8 ≤ 2^64 - 1 ∧
    0 ≤ x + x / 8 ≤ 2^64 - 1 ∧ 0 ≤ x + x / 8 + 6 ≤ 2^64 - 1 ∧
    0 ≤ grown_slots x ≤ 2^64 - 1 ∧ 3 ≤ grown_slots x - x ≤ 2^63 - 1).
  rewrite /grown_slots. lia.
Qed.

Lemma growth_fits x :
  0 < x ≤ max_int i64 -> fits_slots (grown_slots x) ->
  grown_slots x ∈ i64 ∧ 0 < grown_slots x * 8 ≤ max_int i64 ∧ grown_slots x * 8 ∈ u64.
Proof.
  intros Hx Hfit. change (grown_slots x ≤ (2^63 - 1) / 8) in Hfit.
  change (-2^63 ≤ grown_slots x ≤ 2^63 - 1 ∧
    0 < grown_slots x * 8 ≤ 2^63 - 1 ∧ 0 ≤ grown_slots x * 8 ≤ 2^64 - 1).
  destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & ?). lia.
Qed.

Definition growth_expr (b : loc) :=
  (((UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} (Val b)))
     +{IntOp u64, IntOp u64}
     (UnOp (CastOp $ IntOp u64) (IntOp i64)
       ((use{IntOp i64} (Val b)) >>{IntOp i64, IntOp i64}
         (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 3 i32))))
     +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 6 i32)))
    &{IntOp u64, IntOp u64}
      (UnOp NotIntOp (IntOp u64) (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32))))%E.

Section Growth.
  Context `{!refinedcG Σ}.

  Lemma wp_growth_expr b v x (Φ : val -> iProp Σ) :
    has_layout_loc b (it_layout i64) -> val_to_Z v i64 = Some x -> 0 < x ≤ max_int i64 ->
    b ↦ v -∗ (∀ u, ⌜val_to_Z u u64 = Some (grown_slots x)⌝ -∗ b ↦ v -∗ Φ u) -∗
    WP growth_expr b {{ Φ }}.
  Proof.
    iIntros (Hb Hv Hx) "Hb HΦ".
    destruct (growth_range _ Hx) as (Hu & Hshift & Hsum & Hraw & _).
    rewrite /growth_expr. iApply wp_left_operand. iApply wp_left_operand.
    iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_integer_cast _ _ _ _ _ Hv Hu). iIntros (u Hu').
    iApply wp_right_operand. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 3 i64) 3); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ x 3 (x ≫ 3)); [done|done|done| |].
    { split; first done. lia. }
    iIntros (part Hpart). iNext.
    iApply (wp_integer_cast _ _ (x ≫ 3)); [by eapply val_to_of_Z|done|].
    iIntros (extra Hextra).
    iApply (wp_int_arithop _ _ _ _ x (x ≫ 3) (x + (x ≫ 3))); [done|done|done|done|].
    iIntros (sum Hsum'). iNext. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 6 u64) 6); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (x + (x ≫ 3)) 6 (x + (x ≫ 3) + 6));
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (raw Hraw'). iNext. iApply wp_right_operand. iApply wp_operand.
    iApply (wp_cast_int _ _ (i2v 3 u64) 3); [done|done|]. iNext.
    iApply (wp_unsigned_complement _ 3 (i2v growth_mask u64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (x + (x ≫ 3) + 6) growth_mask
      (Z.land (x + (x ≫ 3) + 6) growth_mask)); [by eapply val_to_of_Z|done|done|done|].
    iIntros (r Hr). iNext. iApply ("HΦ" with "[] Hb"). iPureIntro.
    rewrite -(growth_bits _ Hx). by eapply val_to_of_Z.
  Qed.
End Growth.
