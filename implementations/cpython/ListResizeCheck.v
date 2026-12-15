From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import IndexBounds GCLinkControls ListGrowth.

Local Open Scope Z_scope.

(* list_resize skips reallocation only when the new length is in the
   upper half of the current capacity. In particular, insertion can
   shrink an overallocated backing array even as its payload grows. *)
Definition keeps_storage (cap target : Z) :=
  bool_decide (cap >= target) && bool_decide (target >= cap ≫ 1).

Definition inserted_capacity (n cap : Z) :=
  if keeps_storage cap (n+1) then cap else grown_slots (n+1).

Lemma full_reallocates n : keeps_storage n (n+1) = false.
Proof. rewrite /keeps_storage bool_decide_false; first done. lia. Qed.

Lemma inserted_capacity_room n cap :
  0 < n+1 ≤ max_int i64 -> n < inserted_capacity n cap.
Proof.
  intros Hx. rewrite /inserted_capacity. destruct (keeps_storage cap (n+1)) eqn:Hkeep.
  - unfold keeps_storage in Hkeep. apply andb_true_iff in Hkeep as [H _].
    apply bool_decide_eq_true in H. lia.
  - destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & ?). lia.
Qed.

Definition keep_half (m b : loc) :=
  ((use{IntOp i64} (Val b)) ≥{IntOp i64, IntOp i64, i32}
    ((use{IntOp i64} (Val m)) >>{IntOp i64, IntOp i64}
     (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))))%E.

Definition keep_check (m b : loc) :=
  (LogicalAnd (IntOp i32) (IntOp i32) i32
     ((use{IntOp i64} (Val m)) ≥{IntOp i64, IntOp i64, i32} (use{IntOp i64} (Val b)))%E
     (keep_half m b)).

Section Check.
  Context `{!refinedcG Σ}.

  Lemma wp_keep_half m b u v cap x (Φ : val -> iProp Σ) :
    has_layout_loc m (it_layout i64) -> has_layout_loc b (it_layout i64) ->
    val_to_Z u i64 = Some cap -> val_to_Z v i64 = Some x -> 0 ≤ cap ->
    m ↦ u -∗ b ↦ v -∗
    (m ↦ u -∗ b ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (x >= cap ≫ 1))) i32)) -∗
    WP keep_half m b {{ Φ }}.
  Proof.
    iIntros (Hm Hb Hu Hv Hcap) "Hm Hb HΦ".
    rewrite /keep_half. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hu with "Hm"). iIntros "Hm".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ cap 1 (cap ≫ 1)); [done|done|done| |].
    { by split. }
    iIntros (r Hr). iNext. iApply (wp_int_ge _ _ _ x (cap ≫ 1)); [done|by eapply val_to_of_Z|].
    iNext. by iApply ("HΦ" with "Hm Hb").
  Qed.

  Lemma wp_keep_check m b u v cap x (Φ : val -> iProp Σ) :
    has_layout_loc m (it_layout i64) -> has_layout_loc b (it_layout i64) ->
    val_to_Z u i64 = Some cap -> val_to_Z v i64 = Some x -> 0 ≤ cap ->
    m ↦ u -∗ b ↦ v -∗
    (m ↦ u -∗ b ↦ v -∗ Φ (i2v (bool_to_Z (keeps_storage cap x)) i32)) -∗
    WP keep_check m b {{ Φ }}.
  Proof.
    iIntros (Hm Hb Hu Hv Hcap) "Hm Hb HΦ".
    rewrite /keep_check /keeps_storage. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hu with "Hm"). iIntros "Hm".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_int_ge _ _ _ _ _ _ Hu Hv). iNext. rewrite /LogicalAnd.
    destruct (bool_decide (cap >= x)).
    - iApply (wp_if_int _ _ _ _ _ 1); first done. set e := keep_half m b. wp_bind. subst e.
      iApply (wp_keep_half _ _ _ _ _ _ _ Hm Hb Hu Hv Hcap with "Hm Hb"). iIntros "Hm Hb".
      iApply (wp_if_int _ _ _ _ _ _ (i2v_bool_Some _ _)).
      destruct (bool_decide (x >= cap ≫ 1)); iApply @wp_value; by iApply ("HΦ" with "Hm Hb").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. by iApply ("HΦ" with "Hm Hb").
  Qed.
End Check.
