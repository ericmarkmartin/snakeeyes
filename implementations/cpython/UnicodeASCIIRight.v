From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import StringBuffers Branch Stack.
From SnakeEyes.CPython Require Import ASCIIMask ReserveCells IntegerCell TruthOps UCS4Input
  UCS4Widen UCS4ASCII UnicodeUnit UnicodeJoinProbe UnicodeByteLoan.

Local Open Scope Z_scope.

Definition uca_octet (b j : loc) :=
  (use{IntOp u8} ((!{PtrOp} (Val b)) at_offset{it_layout u8, PtrOp, IntOp i64}
    (use{IntOp i64} (Val j))))%E.

Definition uca_promoted b j (explicit : bool) :=
  UnOp (CastOp (IntOp u32)) (IntOp u8)
    (if explicit then UnOp (CastOp (IntOp u8)) (IntOp u8) (uca_octet b j)
     else uca_octet b j).

Section Octet.
  Context `{!refinedcG Σ}.

  Definition uca_right b j q β bs i :=
    (pointer_word b q ∗ integer_field j i64 i ∗ q ↦{β} terminated bs)%I.

  Lemma uca_octet_loan q β bs i c :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some c ->
    ⊢ unit_loan (q ↦{β} terminated bs) q ByteWidth i (byte_val c).
  Proof. intros Hi Hlookup. by apply (byte_unit_loan _ _ _ _ _ Hi Hlookup). Qed.

  Lemma read_uca_octet b j q β bs i c :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some c ->
    ⊢ uj_value (uca_right b j q β bs i) (uca_octet b j) u8 (byte_val c).
  Proof.
    iIntros (Hi Hlookup). iIntros "!>" (Φ) "(Hb & Hj & Hstr) Hnext".
    iDestruct (uca_octet_loan _ _ _ _ _ Hi Hlookup with "Hstr") as
      "(%Haddr & %α & %v & %Hv & Hunit & Hclose)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hunit") as "#Hbound".
    rewrite /uca_octet. wp_bind.
    iApply (wp_read_integer with "Hj"). iIntros (iv Hiv) "Hj".
    wp_bind. iApply (read_cursor with "Hb"). iIntros "Hb".
    wp_bind. iApply (wp_ptr_offset _ _ q _ _ i with "Hbound"); [apply val_to_of_loc|done|].
    iNext. iApply (wp_deref with "Hunit");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hunit". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("Hnext" with "[] [$Hb $Hj Hclose Hunit]"); first done. by iApply "Hclose".
  Qed.

  Lemma read_uca_promoted b j q β bs i c explicit :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some c ->
    ⊢ uj_value (uca_right b j q β bs i) (uca_promoted b j explicit) u32 (byte_val c).
  Proof.
    intros Hi Hlookup. have Hrange := byte_in_range c.
    have H32 : byte_val c ∈ u32 by change (0 ≤ byte_val c ≤ 2^32-1); lia.
    iIntros "!>" (Φ) "HR Hnext". rewrite /uca_promoted.
    iApply wp_operand. iPoseProof (read_uca_octet b j q β bs i c Hi Hlookup) as "#Hread".
    iAssert (∀ v, ⌜val_to_Z v u8 = Some (byte_val c)⌝ -∗ uca_right b j q β bs i -∗
      WP UnOp (CastOp (IntOp u32)) (IntOp u8) (Val v) {{ Φ }})%I with "[Hnext]" as "Hcast".
    { iIntros (v Hv) "HR". iApply (wp_integer_cast _ _ _ _ _ Hv H32).
      iIntros (u Hu). by iApply ("Hnext" with "[] HR"). }
    destruct explicit; last by iApply ("Hread" with "HR Hcast").
    iApply wp_operand. iApply ("Hread" with "HR"). iIntros (v Hv) "HR".
    iApply (wp_integer_cast _ _ _ _ _ Hv (val_to_Z_in_range _ _ _ Hv)).
    iIntros (w Hw). by iApply ("Hcast" with "[] HR").
  Qed.
End Octet.
