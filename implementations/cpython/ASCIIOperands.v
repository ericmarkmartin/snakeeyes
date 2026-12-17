From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory
  TruthDispatch TruthOps GCLinks.

Local Open Scope Z_scope.

Definition scan_alignment (a : loc) :=
  BinOp (EqOp i32) (IntOp u64) (IntOp u64)
    (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 0 i32))
    (BinOp AndOp (IntOp u64) (IntOp u64)
      (UnOp (CastOp (IntOp u64)) PtrOp (use{PtrOp} (Val a))%E)
      (UnOp (CastOp (IntOp u64)) (IntOp i32)
        (BinOp SubOp (IntOp i32) (IntOp i32) (i2v 8 i32) (i2v 1 i32)))).

Definition scan_octet (a : loc) :=
  (use{IntOp u8} (!{PtrOp} (Val a)))%E.

Definition scan_test (a : loc) :=
  BinOp AndOp (IntOp i32) (IntOp i32)
    (UnOp (CastOp (IntOp i32)) (IntOp u8)
      (UnOp (CastOp (IntOp u8)) (IntOp u8) (scan_octet a))) (i2v 128 i32).

Definition scan_read_word (a : loc) :=
  (use{IntOp u64} (UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))))%E.

Section Loads.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wp_scan_alignment R a p Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ valid_pointer R p -∗ R -∗
    (a ↦ val_of_loc p -∗ R -∗
      Φ (i2v (bool_to_Z (bool_decide (p.2 mod 8 = 0))) i32)) -∗
    WP scan_alignment a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha #Hvalid HR Hnext". rewrite /scan_alignment.
    iApply wp_left_operand. iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_link_value with "Hvalid HR"). iIntros (v [Hv _]) "HR".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 8 1 7); [done|done|done|done|].
    iIntros (w Hw). iNext.
    iApply (wp_integer_cast _ _ 7); [by eapply val_to_of_Z|done|].
    iIntros (z Hz). iApply (wp_int_arithop _ _ _ _ p.2 7 (Z.land p.2 7));
      [done|done|done|done|].
    iIntros (u Hu). iNext.
    iApply (wp_int_eq _ _ _ 0 (Z.land p.2 7)); [done|by eapply val_to_of_Z|]. iNext.
    have Heq : bool_decide (0 = Z.land p.2 7) = bool_decide (p.2 mod 8 = 0).
    { change 7 with (Z.ones 3). rewrite Z.land_ones; last done. by apply bool_decide_ext; split. }
    rewrite Heq. by iApply ("Hnext" with "Ha HR").
  Qed.

  Lemma wp_scan_octet_at q R a p b Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ scan_view_at q R p [b] -∗ R -∗
    (a ↦ val_of_loc p -∗ R -∗ Φ [MByte b None]) -∗
    WP scan_octet a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha [_ #Hview] HR Hnext".
    iDestruct ("Hview" with "HR") as "[Hp Hclose]".
    rewrite /scan_octet. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    have Hb : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
    have Hl : has_layout_loc p (it_layout u8) by apply has_layout_loc_1.
    iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hp". rewrite (mem_cast_id_int _ _ _ Hb).
    by iApply ("Hnext" with "Ha (Hclose Hp)").
  Qed.

  Lemma wp_scan_octet R a p b Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ scan_view R p [b] -∗ R -∗
    (a ↦ val_of_loc p -∗ R -∗ Φ [MByte b None]) -∗
    WP scan_octet a {{ Φ }}.
  Proof. exact (wp_scan_octet_at 1%Qp R a p b Φ). Qed.

  Lemma wp_scan_test R a p b Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ scan_view R p [b] -∗ R -∗
    (∀ v, ⌜val_to_Z v i32 = Some (Z.land (byte_val b) 128)⌝ -∗
      a ↦ val_of_loc p -∗ R -∗ Φ v) -∗
    WP scan_test a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha #Hview HR Hnext". rewrite /scan_test.
    iApply wp_left_operand. iApply wp_operand. iApply wp_operand.
    iApply (wp_scan_octet _ _ _ _ _ Ha with "Ha Hview HR"). iIntros "Ha HR".
    have Hb := byte_in_range b.
    iApply (wp_integer_cast _ _ (byte_val b)); [done|change (0 ≤ byte_val b ≤ 255); lia|].
    iIntros (v Hv). iApply (wp_integer_cast _ _ _ _ _ Hv).
    { change (-2147483648 ≤ byte_val b ≤ 2147483647). lia. }
    iIntros (w Hw). iApply (wp_int_arithop _ _ _ _ (byte_val b) 128 (Z.land (byte_val b) 128));
      [done|done|done|done|].
    iIntros (z Hz). iNext.
    iApply ("Hnext" with "[] Ha HR"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_scan_read_word_at q R a p bs Φ :
    has_layout_loc a void* -> word_aligned p -> length bs = 8%nat ->
    a ↦ val_of_loc p -∗ scan_view_at q R p bs -∗ R -∗
    (a ↦ val_of_loc p -∗ R -∗ Φ (scan_bytes bs)) -∗
    WP scan_read_word a {{ Φ }}.
  Proof.
    iIntros (Ha Hp Hlen) "Ha [_ #Hview] HR Hnext".
    iDestruct ("Hview" with "HR") as "[Hp Hclose]".
    rewrite /scan_read_word. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    have Hv := load_octets bs Hlen.
    iApply (wp_deref with "Hp");
      [by right|apply val_to_of_loc|by apply word_layout|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hp". rewrite (mem_cast_id_int _ _ _ Hv).
    by iApply ("Hnext" with "Ha (Hclose Hp)").
  Qed.

  Lemma wp_scan_read_word R a p bs Φ :
    has_layout_loc a void* -> word_aligned p -> length bs = 8%nat ->
    a ↦ val_of_loc p -∗ scan_view R p bs -∗ R -∗
    (a ↦ val_of_loc p -∗ R -∗ Φ (scan_bytes bs)) -∗
    WP scan_read_word a {{ Φ }}.
  Proof. exact (wp_scan_read_word_at 1%Qp R a p bs Φ). Qed.
End Loads.
