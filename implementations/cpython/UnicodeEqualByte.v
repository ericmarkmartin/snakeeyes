From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ASCIIMask ReserveCells IntegerCell TruthOps UCS4Input
  UCS4Widen UnicodeUnit UnicodeByteLoan UnicodeJoinProbe UnicodeEqualEncoding UnicodeEqualExpression
  UnicodeEqualRange Probe SequenceCheck.

Local Open Scope Z_scope.

Definition ue_octet_at (a : loc) (j : nat) :=
  UnOp (CastOp (IntOp u32)) (IntOp u8)
    (use{IntOp u8} ((!{PtrOp} (Val a)) at_offset{it_layout u8, PtrOp, IntOp i32}
      (i2v (Z.of_nat j) i32)))%E.

Definition ue_different a k j part :=
  BinOp (NeOp i32) (IntOp u32) (IntOp u32) (ue_octet_at a j) (ue_expression k part).

Lemma ue_offset q i j :
  (ue_at q i offset{it_layout u8}ₗ Z.of_nat j) =
    unit_address q ByteWidth (Z.of_nat (i + j)).
Proof.
  rewrite offset_loc_sz1 // unit_offset /ue_at Nat2Z.inj_add shift_loc_assoc.
  by rewrite /unit_kind Z.mul_1_l.
Qed.

Section Byte.
  Context `{!refinedcG Σ}.

  (* The array subscript is a promoted int literal. The byte at
     that offset is then promoted separately to unsigned Py_UCS4. *)
  Lemma read_ue_octet a q β bs i j y :
    (j < 4)%nat -> bs !! (i + j)%nat = Some y ->
    ⊢ uj_value (pointer_word a (ue_at q i) ∗ q ↦{β} scan_bytes bs)
      (ue_octet_at a j) u32 (byte_val y).
  Proof.
    intros Hj Hy. iIntros "!>" (Φ) "[Ha Hstr] Hnext".
    have Hlookup : bs !! Z.to_nat (Z.of_nat (i + j)) = Some y by rewrite Nat2Z.id.
    iDestruct (byte_unit_loan _ _ _ _ _ (Nat2Z.is_nonneg _) Hlookup with "Hstr") as
      "(%Haddr & %α & %v & %Hv & Hunit & Hclose)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hunit") as "#Hbound".
    iEval (rewrite -ue_offset) in "Hbound".
    have Hfit : Z.of_nat j ∈ i32 by change (-2^31 ≤ Z.of_nat j ≤ 2^31 - 1); lia.
    rewrite /ue_octet_at. iApply wp_operand. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_ptr_offset _ _ (ue_at q i) _ _ (Z.of_nat j) with "Hbound").
    - apply val_to_of_loc.
    - exact (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hfit)).
    - iNext. rewrite ue_offset. iApply (wp_deref with "Hunit");
        [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
      iNext. iIntros (st) "Hunit". rewrite (mem_cast_id_int _ _ _ Hv).
      iApply (wp_integer_cast _ _ _ _ _ Hv).
      { change (0 ≤ byte_val y ≤ 2^32 - 1). have := byte_in_range y. lia. }
      iIntros (w Hw). iApply ("Hnext" with "[] [$Ha Hclose Hunit]"); first done.
      by iApply "Hclose".
  Qed.

  Definition ue_operands a b k q β bs i c :=
    (integer_field k u32 c ∗ ue_span a b q β bs i)%I.

  Lemma read_ue_different a b k q β bs i c j part :
    0 ≤ c -> ue_valid_part part -> (j < 4)%nat -> (i + j < length bs)%nat ->
    ⊢ reads_flag (ue_operands a b k q β bs i c) (ue_different a k j part)
        (bool_decide (ue_rest bs i !! j ≠ Some (ue_octet c part))).
  Proof.
    intros Hc Hpart Hj Hroom. destruct (lookup_lt_is_Some_2 bs _ Hroom) as [y Hy].
    rewrite /ue_rest lookup_drop list_lookup_fmap Hy /=.
    iIntros "!>" (Φ) "[Hc (Ha & Hb & Hstr)] Hnext".
    iPoseProof (read_ue_octet a q β bs i j y Hj Hy) as "#Hbyte".
    iPoseProof (read_ue_expression k _ _ Hc Hpart) as "#Hexpr".
    rewrite /ue_different. iApply wp_left_operand.
    iApply ("Hbyte" with "[$Ha $Hstr]"). iIntros (v Hv) "[Ha Hstr]".
    iApply wp_right_operand. iApply ("Hexpr" with "Hc"). iIntros (w Hw) "Hc".
    iApply (wp_int_ne _ _ _ _ _ _ Hv Hw). iNext.
    iApply ("Hnext" with "[] [$Hc $Ha $Hb $Hstr]"). iPureIntro. rewrite i2v_bool_Some.
    by rewrite (bool_decide_ext (byte_val y ≠ ue_octet c part)
      (Some (byte_val y) ≠ Some (ue_octet c part)) ltac:(split; congruence)).
  Qed.
End Byte.
