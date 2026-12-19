From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Probe IndexBounds IntegerCell TruthOps SequenceCheck UnicodeJoinProbe.

Local Open Scope Z_scope.

Definition ue_outside (n size : Z) :=
  bool_decide (n >= size) || bool_decide (n < size `quot` 4).

Lemma ue_rejected s bytes :
  ue_outside (character_count s) (character_count bytes) = true ->
  uncached_equal s bytes = 0.
Proof.
  rewrite /ue_outside /character_count /uncached_equal orb_true_iff.
  destruct (Nat.leb_spec0 (length bytes) (length s)); first done.
  rewrite Z.quot_div_nonneg; [|lia|lia]. intros [H|H];
    apply bool_decide_eq_true_1 in H; first lia.
  rewrite /equal_utf8. destruct (existsb surrogate s); first done.
  rewrite /same_text. match goal with |- (if ?d then _ else _) = _ => destruct d end; last done.
  subst bytes. have [Hlo Hhi] := utf8_extent s.
  have Hbound := Z.div_le_upper_bound (Z.of_nat (length (flat_map utf8_char s))) 4
    (Z.of_nat (length s)) ltac:(lia) ltac:(lia).
  lia.
Qed.

Lemma ue_pass s bytes :
  ue_outside (character_count s) (character_count bytes) = false ->
  (length s < length bytes)%nat ∧ uncached_equal s bytes = equal_utf8 s bytes.
Proof.
  rewrite /ue_outside /character_count orb_false_iff. intros [H _].
  apply bool_decide_eq_false_1 in H. rewrite /uncached_equal.
  destruct (Nat.leb_spec0 (length bytes) (length s)); first lia. split; [lia|done].
Qed.

Definition ue_unsigned (k : loc) :=
  UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val k))%E.

Definition ue_outside_test len size :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (BinOp (GeOp i32) (IntOp u64) (IntOp u64) (ue_unsigned len) (ue_unsigned size))
    (BinOp (LtOp i32) (IntOp u64) (IntOp u64) (ue_unsigned len)
      (BinOp DivOp (IntOp u64) (IntOp u64) (ue_unsigned size)
        (UnOp (CastOp (IntOp u64)) (IntOp i32) (Val (i2v 4 i32))))).

Section Bounds.
  Context `{!refinedcG Σ}.

  Lemma read_ue_unsigned k n :
    0 ≤ n -> ⊢ uj_value (integer_field k i64 n) (ue_unsigned k) u64 n.
  Proof.
    intros Hn. iIntros "!>" (Φ) "Hk Hnext". rewrite /ue_unsigned. iApply wp_operand.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iApply (wp_integer_cast _ _ _ _ _ Hv).
    { have Hmax := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ n ≤ 2^63-1) in Hmax. change (0 ≤ n ≤ 2^64-1). lia. }
    iIntros (w Hw). by iApply ("Hnext" with "[] Hk").
  Qed.

  Lemma read_ue_outside len size n m :
    0 ≤ n -> 0 ≤ m ->
    ⊢ reads_flag (integer_field len i64 n ∗ integer_field size i64 m)
      (ue_outside_test len size) (ue_outside n m).
  Proof.
    iIntros (Hn Hm). iPoseProof (read_ue_unsigned len _ Hn) as "#Hleft".
    iPoseProof (read_ue_unsigned size _ Hm) as "#Hright".
    iApply flag_or.
    - iIntros "!>" (Φ) "[Hn Hm] Hnext". iApply wp_left_operand.
      iApply ("Hleft" with "Hn"). iIntros (v Hv) "Hn".
      iApply wp_right_operand. iApply ("Hright" with "Hm"). iIntros (w Hw) "Hm".
      iApply (wp_int_ge _ _ _ _ _ _ Hv Hw). iNext.
      iApply ("Hnext" with "[] [$Hn $Hm]"). by rewrite i2v_bool_Some.
    - iIntros "!>" (Φ) "[Hn Hm] Hnext". iApply wp_left_operand.
      iApply ("Hleft" with "Hn"). iIntros (v Hv) "Hn".
      iApply wp_right_operand. iApply wp_left_operand.
      iApply ("Hright" with "Hm"). iIntros (w Hw) "Hm".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 4 u64) 4); [done|done|]. iNext.
      iApply (wp_int_arithop _ _ _ _ m 4 (m `quot` 4)); [done|done|done| |].
      { have Hmax := val_to_Z_in_range _ _ _ Hw. change (0 ≤ m ≤ 2^64 - 1) in Hmax.
        split; first done. change (0 ≤ m `quot` 4 ≤ 2^64-1). rewrite Z.quot_div_nonneg; lia. }
      iIntros (q Hq). iNext.
      iApply (wp_order _ _ _ _ (m `quot` 4) false _ Hv); first by eapply val_to_of_Z.
      iNext. iApply ("Hnext" with "[] [$Hn $Hm]"). by rewrite i2v_bool_Some.
  Qed.
End Bounds.
