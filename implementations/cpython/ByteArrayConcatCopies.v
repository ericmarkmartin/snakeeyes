From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells ASCIIMask BufferStorage MemCopyModel
  ByteArrayNewFinish ByteArrayConcatCode ByteArrayConcatFrame ByteArrayConcatLength
  ByteArrayConcatSpan ConcatCopy.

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
    iIntros "#Hp #Hdst".
    iPoseProof (read_array_base (ac_result s) p base with "Hp") as "#Hread".
    iPoseProof (read_concat_tail s _ _ _ first xs with "Hread Hdst") as "#Htail".
    iIntros "!>" (Φ) "(Hptr & Hbase & Hspan) Hnext".
    iApply ("Htail" with "[$Hptr $Hbase $Hspan]"). iIntros "([Hptr Hbase] & Hspan)".
    by iApply ("Hnext" with "[$Hptr $Hbase $Hspan]").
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
    iPoseProof (read_array_base (ac_result s) p base with "Hp") as "#Hread".
    ac_jump.
    iApply (wps_concat_copies with "Hcopy Hread [$Hptr $Hbase] Hdst Hleft Hright").
    iIntros "[Hptr Hbase] Hdst Hleft Hright".
    by iApply ("Hnext" with "Hptr Hbase Hdst Hleft Hright").
  Qed.
End Copy.
