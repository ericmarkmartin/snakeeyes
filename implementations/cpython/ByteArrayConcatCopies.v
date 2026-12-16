From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells ASCIIMask BufferStorage MemCopyModel
  ByteArrayNewFinish ByteArrayConcatCode ByteArrayConcatFrame ByteArrayConcatLength
  ByteArrayConcatSpan.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ac_tail s :=
  ((use{PtrOp} ((!{PtrOp} (Val (ac_result s))) at{struct_bytearrayobject} "ob_bytes"))
    at_offset{it_layout u8, PtrOp, IntOp i64} (ac_read (ac_va s)))%E.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (xs ys : list byte) (Φ : val -> iProp Σ).

  Lemma read_ac_tail s p base first xs :
    loc_in_bounds p 56 -∗ loc_in_bounds (base +ₗ length xs) 0 -∗
    reads_ptr (pointer_word (ac_result s) p ∗ pointer_word (p +ₗ 32) base ∗
      ac_span (ac_va s) first xs) (ac_tail s) (base +ₗ length xs).
  Proof.
    iIntros "#Hp #Hdst !>" (Φ) "(Hptr & Hbase & Hspan) Hnext".
    iDestruct "Hspan" as "(Hlen & Hsrc & Hbytes)".
    iPoseProof (read_array_base (ac_result s) p base with "Hp") as "#Hread".
    have Heq : (base offset{it_layout u8}ₗ Z.of_nat (length xs)) = base +ₗ length xs.
    { change (base +ₗ (1 * Z.of_nat (length xs)) = base +ₗ length xs). by rewrite Z.mul_1_l. }
    iEval (rewrite -Heq) in "Hdst". rewrite /ac_tail. wp_bind.
    iApply (wp_ac_length with "Hlen"). iIntros (v Hv) "Hlen".
    iApply wp_right_operand. iApply ("Hread" with "[$Hptr $Hbase]"). iIntros "[Hptr Hbase]".
    iApply (wp_ptr_offset _ _ _ _ _ (Z.of_nat (length xs)) with "Hdst");
      [apply val_to_of_loc|done|]. iNext. rewrite Heq. iApply "Hnext".
    iFrame "Hptr Hbase". by iFrame.
  Qed.

  Local Lemma wps_copy_call api p P dest dst first xs next blocks Φ :
    fntbl_entry api memcpy_body -∗ reads_ptr P dest dst -∗
    P -∗ byte_block dst (length xs) -∗ ac_span p first xs -∗
    (P -∗ dst ↦ scan_bytes xs -∗ ac_span p first xs -∗ WPs next {{ blocks, Φ }}) -∗
    WPs (expr: Call (Val api) [dest; ac_source p; ac_amount p]; next) {{ blocks, Φ }}.
  Proof.
    iIntros "Hcopy Hdest HP Hdst Hsrc Hnext". wps_bind.
    iApply (wp_ac_copy with "Hcopy Hdest HP Hdst Hsrc"). iIntros "HP Hdst Hsrc".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "HP Hdst Hsrc").
  Qed.

  Lemma wps_ac_copies e s p base first second xs ys Φ :
    fntbl_entry (ac_copy e) memcpy_body -∗ loc_in_bounds p 56 -∗
    pointer_word (ac_result s) p -∗ pointer_word (p +ₗ 32) base -∗
    byte_block base (length (xs ++ ys)) -∗ ac_span (ac_va s) first xs -∗ ac_span (ac_vb s) second ys -∗
    (pointer_word (ac_result s) p -∗ pointer_word (p +ₗ 32) base -∗
      base ↦ scan_bytes (xs ++ ys) -∗ ac_span (ac_va s) first xs -∗ ac_span (ac_vb s) second ys -∗
      WPs Goto "#3" {{ ac_blocks e s, ac_post s Φ }}) -∗
    WPs Goto "#10" {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "#Hcopy #Hp Hptr Hbase Hdst Hleft Hright Hnext".
    iEval (rewrite length_app (split_block _ (length xs + length ys) (length xs) ltac:(lia))
      Nat.add_comm Nat.add_sub) in "Hdst". iDestruct "Hdst" as "[Hfirst Hlast]".
    iAssert (loc_in_bounds (base +ₗ length xs) 0) as "#Htail".
    { iDestruct "Hlast" as (old) "[_ Hraw]". by iApply heap_mapsto_loc_in_bounds_0. }
    iPoseProof (read_array_base (ac_result s) p base with "Hp") as "#Hread".
    iPoseProof (read_ac_tail s p base first xs with "Hp Htail") as "#Hdest".
    ac_jump.
    iApply (wps_copy_call with "Hcopy Hread [$Hptr $Hbase] Hfirst Hleft").
    iIntros "[Hptr Hbase] Hfirst Hleft".
    iApply (wps_copy_call with "Hcopy Hdest [$Hptr $Hbase $Hleft] Hlast Hright").
    iIntros "(Hptr & Hbase & Hleft) Hlast Hright".
    iApply ("Hnext" with "Hptr Hbase [Hfirst Hlast] Hleft Hright").
    rewrite /scan_bytes fmap_app heap_mapsto_app length_fmap. by iFrame.
  Qed.
End Copy.
