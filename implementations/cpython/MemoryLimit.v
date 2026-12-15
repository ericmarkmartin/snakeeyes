From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import SequenceCheck GCMalloc.

Local Open Scope Z_scope.

Definition signed_limit :=
  UnOp (CastOp (IntOp u64)) (IntOp i64) (Val (i2v (max_int i64) i64)).
Definition size_excess (a : loc) :=
  BinOp (GtOp i32) (IntOp u64) (IntOp u64) (use{IntOp u64} (Val a))%E signed_limit.

Definition product_excess (a b : loc) :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (BinOp (NeOp i32) (IntOp u64) (IntOp u64) (use{IntOp u64} (Val b))%E
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (Val (i2v 0 i32))))
    (BinOp (GtOp i32) (IntOp u64) (IntOp u64) (use{IntOp u64} (Val a))%E
      (BinOp DivOp (IntOp u64) (IntOp u64) signed_limit (use{IntOp u64} (Val b))%E)).

Lemma quotient_limit n k :
  0 < k ->
  (max_int i64 `quot` k) ∈ u64 ∧
  (n > max_int i64 `quot` k ↔ n * k > max_int i64).
Proof.
  intros Hk. rewrite Z.quot_div_nonneg; [|done|done].
  split.
  - change (0 ≤ 9223372036854775807 `div` k ≤ 18446744073709551615).
    split; [by apply Z.div_pos|apply Z.div_le_upper_bound; lia].
  - split.
    + intros Hn. destruct (decide (n * k > max_int i64)); first done.
      have Hle : n ≤ max_int i64 `div` k by apply Z.div_le_lower_bound; lia.
      lia.
    + intros Hn. apply Z.lt_gt. apply Z.div_lt_upper_bound; lia.
Qed.

Section Limits.
  Context `{!refinedcG Σ}.

  Lemma wp_size_excess a v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout u64) -> val_to_Z v u64 = Some n ->
    a ↦ v -∗
    (a ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (n > max_int i64))) i32)) -∗
    WP size_excess a {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha Hnext". rewrite /size_excess. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ n (max_int i64)); [done|done|]. iNext. by iApply "Hnext".
  Qed.

  (* The division is evaluated only for a nonzero element size. The
     computed test is equivalent to checking the mathematical product,
     including when that product would overflow size_t. *)
  Lemma wp_product_excess a b u v n k (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout u64) -> has_layout_loc b (it_layout u64) ->
    val_to_Z u u64 = Some n -> val_to_Z v u64 = Some k ->
    a ↦ u -∗ b ↦ v -∗
    (a ↦ u -∗ b ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (n * k > max_int i64))) i32)) -∗
    WP product_excess a b {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hu Hv) "Ha Hb Hnext". rewrite /product_excess /LogicalAnd. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb". wp_bind.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext. wp_bind.
    iApply (wp_int_ne _ _ _ k 0); [done|done|]. iNext.
    destruct (decide (k = 0)) as [->|Hnz].
    - rewrite Z.mul_0_r bool_decide_false; last done.
      iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
    - have Hk := val_to_Z_in_range _ _ _ Hv. change (0 ≤ k ≤ 18446744073709551615) in Hk.
      destruct (quotient_limit n k ltac:(lia)) as [Hrange Hiff].
      rewrite (bool_decide_true (k ≠ 0)); last done.
      iApply (wp_if_int _ _ _ _ _ 1); first done. wp_bind.
      iApply (wp_int_local _ _ _ _ _ Ha Hu with "Ha"). iIntros "Ha". wp_bind.
      iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext. wp_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb". wp_bind.
      iApply (wp_int_arithop _ _ _ _ (max_int i64) k (max_int i64 `quot` k)); [done|done|done|done|].
      iIntros (q Hq). iNext. wp_bind.
      iApply (wp_int_gt _ _ _ n (max_int i64 `quot` k)); [done|by eapply val_to_of_Z|]. iNext.
      rewrite (bool_decide_ext _ _ Hiff).
      destruct (bool_decide (n * k > max_int i64)).
      + iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
      + iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
  Qed.
End Limits.
