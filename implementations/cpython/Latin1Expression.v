From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIMask UCS4Widen UCS4ASCII Latin1Bytes.

Local Open Scope Z_scope.

Inductive latin_piece := SingleOctet | LeadingOctet | TrailingOctet.

Definition latin_octet piece b :=
  match piece with
  | SingleOctet => b
  | LeadingOctet => latin_lead b
  | TrailingOctet => latin_tail b
  end.

Definition latin_word piece (k : loc) : expr :=
  let ch := (use{IntOp u32} (Val k))%E in
  match piece with
  | SingleOctet => ch
  | LeadingOctet =>
      ((UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 192 i32)) |{IntOp u32, IntOp u32}
        (ch >>{IntOp u32, IntOp u32} (UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 6 i32))))%E
  | TrailingOctet =>
      ((UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 128 i32)) |{IntOp u32, IntOp u32}
        (ch &{IntOp u32, IntOp u32} (UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 63 i32))))%E
  end.

Definition latin_value piece k := UnOp (CastOp (IntOp u8)) (IntOp u32) (latin_word piece k).

Lemma latin_u32 b : val_of_Z (byte_val b) u32 None = Some (i2v (byte_val b) u32).
Proof.
  apply unit_encoded. change (0 ≤ byte_val b ≤ 4294967295). have := byte_in_range b. lia.
Qed.

Lemma latin_u8 b : val_of_Z (byte_val b) u8 None = Some [MByte b None].
Proof.
  rewrite -octet_encoded. apply unit_encoded.
  change (0 ≤ byte_val b ≤ 255). have := byte_in_range b. lia.
Qed.

Section Value.
  Context `{!refinedcG Σ}.

  Definition latin_loaded k b :=
    (⌜has_layout_loc k (it_layout u32)⌝ ∗ k ↦ i2v (byte_val b) u32)%I.

  Lemma wp_latin_word piece k b (Φ : val -> iProp Σ) :
    latin_loaded k b -∗
    (∀ v, ⌜val_of_Z (byte_val (latin_octet piece b)) u32 None = Some v⌝ -∗
      latin_loaded k b -∗ Φ v) -∗
    WP latin_word piece k {{ Φ }}.
  Proof.
    iIntros "[%Hk Hk] Hnext". have Hb := val_to_of_Z _ _ _ _ (latin_u32 b).
    destruct piece; rewrite /latin_word /latin_octet.
    - iApply (wp_int_local _ _ _ _ _ Hk Hb with "Hk"). iIntros "Hk".
      iApply ("Hnext" with "[] [$Hk]"); last done. iPureIntro. by apply latin_u32.
    - iApply wp_left_operand. iApply (wp_cast_int _ _ (i2v 192 u32) 192); [done|done|]. iNext.
      iApply wp_right_operand. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hk Hb with "Hk"). iIntros "Hk".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 6 u32) 6); [done|done|]. iNext.
      iApply (wp_int_arithop _ _ _ _ (byte_val b) 6 (byte_val b ≫ 6)); [done|done|done| |].
      { split; first done. exact (proj1 (byte_in_range b)). }
      iIntros (v Hv). iNext.
      iApply (wp_int_arithop _ _ _ _ 192 (byte_val b ≫ 6) (byte_val (latin_lead b)));
        [done|by eapply val_to_of_Z|by rewrite /int_arithop_result latin_lead_bits|done|].
      iIntros (u Hu). iNext. by iApply ("Hnext" with "[] [$Hk]").
    - iApply wp_left_operand. iApply (wp_cast_int _ _ (i2v 128 u32) 128); [done|done|]. iNext.
      iApply wp_right_operand. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hk Hb with "Hk"). iIntros "Hk".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 63 u32) 63); [done|done|]. iNext.
      iApply (wp_int_arithop _ _ _ _ (byte_val b) 63 (Z.land (byte_val b) 63)); [done|done|done|done|].
      iIntros (v Hv). iNext.
      iApply (wp_int_arithop _ _ _ _ 128 (Z.land (byte_val b) 63) (byte_val (latin_tail b)));
        [done|by eapply val_to_of_Z|by rewrite /int_arithop_result latin_tail_bits|done|].
      iIntros (u Hu). iNext. by iApply ("Hnext" with "[] [$Hk]").
  Qed.

  Lemma wp_latin_value piece k b (Φ : val -> iProp Σ) :
    latin_loaded k b -∗
    (latin_loaded k b -∗ Φ [MByte (latin_octet piece b) None]) -∗
    WP latin_value piece k {{ Φ }}.
  Proof.
    iIntros "Hk Hnext". rewrite /latin_value. iApply wp_operand.
    iApply (wp_latin_word with "Hk"). iIntros (u Hu) "Hk".
    iApply (wp_cast_int _ _ [MByte (latin_octet piece b) None] _ _ _ _ (val_to_of_Z _ _ _ _ Hu)).
    - rewrite (val_of_Z_to_prov _ _ _ _ Hu). by apply latin_u8.
    - iNext. by iApply "Hnext".
  Qed.
End Value.
