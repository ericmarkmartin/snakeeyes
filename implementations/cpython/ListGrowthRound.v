From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps GenericBounds ListGrowth ListResizeCheck
  ListResizeFrame.

Local Open Scope Z_scope.

(* CPython suppresses overallocation when the requested increase
   exceeds the proposed spare capacity. The alternative rounds up to
   the next four-slot boundary in size_t, even for PY_SSIZE_T_MAX. *)
Definition rounded_slots (x : Z) := (x + 3) / 4 * 4.
Definition chosen_slots (n x : Z) :=
  if decide (x - n > grown_slots x - x) then rounded_slots x else grown_slots x.
Definition resize_capacity n x cap :=
  if keeps_storage cap x then cap else chosen_slots n x.

Lemma chosen_slots_room n x :
  0 < x ≤ max_int i64 -> x ≤ chosen_slots n x.
Proof.
  intros Hx. destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & Hextra).
  rewrite /chosen_slots /rounded_slots. case_decide; lia.
Qed.

Lemma chosen_slots_small n x :
  0 < x ≤ max_int i64 -> x - n ≤ 1 -> chosen_slots n x = grown_slots x.
Proof.
  intros Hx Hn. destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & Hextra).
  rewrite /chosen_slots decide_False; [done|lia].
Qed.

Lemma resize_capacity_room n x cap :
  0 < x ≤ max_int i64 -> x ≤ resize_capacity n x cap.
Proof.
  intros Hx. rewrite /resize_capacity.
  destruct (keeps_storage cap x) eqn:Hkeep; last by apply chosen_slots_room.
  apply andb_true_iff in Hkeep as [Hcap _]. apply bool_decide_eq_true in Hcap. lia.
Qed.

Lemma rounded_bits x :
  0 < x ≤ max_int i64 -> Z.land (x + 3) growth_mask = rounded_slots x.
Proof.
  intros Hx. rewrite /growth_mask Z.land_assoc Z.land_ones; last done.
  rewrite Z.mod_small; last (change (0 < x ≤ 2^63 - 1) in Hx; lia).
  rewrite -Z.sub_land_same_l Z.land_ones; last done.
  change (x + 3 - (x + 3) mod 4 = rounded_slots x).
  rewrite /rounded_slots. lia.
Qed.

Definition rounded_expr (b : loc) :=
  (((UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} (Val b)))
    +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)))
   &{IntOp u64, IntOp u64}
    (UnOp NotIntOp (IntOp u64) (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32))))%E.

Section Round.
  Context `{!refinedcG Σ}.

  Definition resize_target_request e base n x cap R (K : loc -> iProp Σ) :=
    if keeps_storage cap x then K base else resize_request e base (chosen_slots n x) R K.

  Lemma wp_rounded_expr b v x (Φ : val -> iProp Σ) :
    has_layout_loc b (it_layout i64) -> val_to_Z v i64 = Some x -> 0 < x ≤ max_int i64 ->
    b ↦ v -∗ (∀ u, ⌜val_to_Z u u64 = Some (rounded_slots x)⌝ -∗ b ↦ v -∗ Φ u) -∗
    WP rounded_expr b {{ Φ }}.
  Proof.
    iIntros (Hb Hv Hx) "Hb HΦ".
    have Hu : x ∈ u64 by apply (proj1 (growth_range _ Hx)).
    have Hsum : x+3 ∈ u64.
    { change (0 ≤ x+3 ≤ 2^64-1). change (0 < x ≤ 2^63-1) in Hx. lia. }
    rewrite /rounded_expr. iApply wp_left_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_integer_cast _ _ _ _ _ Hv Hu). iIntros (u Hu').
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 3 u64) 3); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ x 3 (x+3)); [done|done|done|done|].
    iIntros (raw Hraw). iNext. iApply wp_right_operand. iApply wp_operand.
    iApply (wp_cast_int _ _ (i2v 3 u64) 3); [done|done|]. iNext.
    iApply (wp_unsigned_complement _ 3 (i2v growth_mask u64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (x+3) growth_mask (Z.land (x+3) growth_mask));
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (r Hr). iNext. iApply ("HΦ" with "[] Hb"). iPureIntro.
    rewrite -(rounded_bits _ Hx). by eapply val_to_of_Z.
  Qed.
End Round.
