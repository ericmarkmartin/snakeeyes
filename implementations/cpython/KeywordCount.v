From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch VectorCount.
From SnakeEyes.CPython Require Import TruthOps VectorCount.

Local Open Scope Z_scope.

Lemma kw_encode_bit n :
  0 ≤ n < offset_bit -> Z.lor n offset_bit = encode_count n true.
Proof.
  intros [Hlo Hhi].
  have Hmask : Z.land n offset_bit = 0.
  { apply Z.bits_inj. intros i. rewrite Z.land_spec Z.bits_0.
    destruct (decide (i < 63)) as [Hlt|Hge].
    - rewrite (_ : offset_bit = 1 ≪ 63); last done.
      by rewrite Z.shiftl_spec_low // andb_false_r.
    - by rewrite (proj1 (Z.bounded_iff_bits_nonneg 63 n ltac:(done) Hlo) Hhi i ltac:(lia)). }
  by rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor.
Qed.

Definition kw_flagged (cell : loc) :=
  BinOp OrOp (IntOp u64) (IntOp u64)
    (UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val cell))%E)
    vector_offset_expr.

Section Flags.
  Context `{!refinedcG Σ}.

  (* CPython sets the high flag for the new argument array, even for
     a call with zero positional arguments and only keyword values. *)
  Lemma wp_kw_flagged cell v n (Φ : val -> iProp Σ) :
    has_layout_loc cell (it_layout i64) ->
    val_to_Z v i64 = Some n -> 0 ≤ n ->
    cell ↦ v -∗
    (∀ u, ⌜val_to_Z u u64 = Some (encode_count n true)⌝ -∗ cell ↦ v -∗ Φ u) -∗
    WP kw_flagged cell {{ Φ }}.
  Proof.
    iIntros (Hcell Hv Hn) "Hcell Hnext".
    have Hrange := val_to_Z_in_range _ _ _ Hv.
    change (-2^63 ≤ n ≤ 2^63 - 1) in Hrange.
    have Hlt : n < offset_bit by rewrite /offset_bit; lia.
    rewrite /kw_flagged. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hcell Hv with "Hcell"). iIntros "Hcell".
    iApply (wp_integer_cast _ _ n); first done.
    { change (0 ≤ n ≤ 2^64-1). lia. }
    iIntros (u Hu). iApply wp_right_operand. iApply wp_vector_offset. iIntros (bit Hbit).
    iApply (wp_int_arithop _ _ _ _ n offset_bit (Z.lor n offset_bit)); [done|done|done|done|].
    iIntros (raw Hraw). iNext. iApply ("Hnext" with "[] Hcell").
    iPureIntro. rewrite kw_encode_bit in Hraw; last done. by eapply val_to_of_Z.
  Qed.
End Flags.
