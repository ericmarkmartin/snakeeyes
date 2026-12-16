From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields Payload ASCIIMask BufferStorage MemCopyModel
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatSpan.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition concat_tail dest s :=
  (dest at_offset{it_layout u8, PtrOp, IntOp i64} (ac_read (ac_va s)))%E.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (xs ys : list byte) (Φ : val -> iProp Σ).

  (* Caesium evaluates the index before the base in this expression.
     The index can be a descriptor field or a separately saved length. *)
  Lemma read_concat_offset P Q dest len base (n : nat) :
    reads_ptr P dest base -∗ reads_size Q len (Z.of_nat n) -∗
    loc_in_bounds (base +ₗ Z.of_nat n) 0 -∗
    reads_ptr (P ∗ Q) (dest at_offset{it_layout u8, PtrOp, IntOp i64} len)%E
      (base +ₗ Z.of_nat n).
  Proof.
    iIntros "#Hread #Hlen #Hdst !>" (Φ) "[HP HQ] Hnext".
    have Heq : (base offset{it_layout u8}ₗ Z.of_nat n) = base +ₗ Z.of_nat n.
    { change (base +ₗ (1 * Z.of_nat n) = base +ₗ Z.of_nat n). by rewrite Z.mul_1_l. }
    iEval (rewrite -Heq) in "Hdst". wp_bind.
    iApply ("Hlen" with "HQ"). iIntros (v Hv) "HQ".
    iApply wp_right_operand. iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_ptr_offset _ _ _ _ _ (Z.of_nat n) with "Hdst");
      [apply val_to_of_loc|done|]. iNext. rewrite Heq. by iApply ("Hnext" with "[$HP $HQ]").
  Qed.

  Lemma read_concat_tail s P dest base first xs :
    reads_ptr P dest base -∗ loc_in_bounds (base +ₗ length xs) 0 -∗
    reads_ptr (P ∗ ac_span (ac_va s) first xs) (concat_tail dest s) (base +ₗ length xs).
  Proof.
    iIntros "Hread Hdst". iApply (read_concat_offset with "Hread [] Hdst").
    iIntros "!>" (Φ) "[Hlen Hrest] Hnext".
    iApply (wp_ac_length with "Hlen"). iIntros (v Hv) "Hlen".
    by iApply ("Hnext" with "[] [$Hlen $Hrest]").
  Qed.

  Lemma wps_concat_copy api p P dest dst first xs next blocks Φ :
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


  (* Both entry points use the same pair of memcpy calls. The
     destination expression is evaluated anew for the second call. *)
  Lemma wps_concat_copies api s P dest base first second xs ys next blocks Φ :
    fntbl_entry api memcpy_body -∗ reads_ptr P dest base -∗ P -∗
    byte_block base (length (xs ++ ys)) -∗ ac_span (ac_va s) first xs -∗ ac_span (ac_vb s) second ys -∗
    (P -∗ base ↦ scan_bytes (xs ++ ys) -∗ ac_span (ac_va s) first xs -∗
      ac_span (ac_vb s) second ys -∗ WPs next {{ blocks, Φ }}) -∗
    WPs (expr: Call (Val api) [dest; ac_source (ac_va s); ac_amount (ac_va s)];
         expr: Call (Val api) [concat_tail dest s; ac_source (ac_vb s); ac_amount (ac_vb s)];
         next) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hcopy #Hread HP Hdst Hleft Hright Hnext".
    iEval (rewrite length_app (split_block _ (length xs + length ys) (length xs) ltac:(lia))
      Nat.add_comm Nat.add_sub) in "Hdst". iDestruct "Hdst" as "[Hfirst Hlast]".
    iAssert (loc_in_bounds (base +ₗ length xs) 0) as "#Htail".
    { iDestruct "Hlast" as (old) "[_ Hraw]". by iApply heap_mapsto_loc_in_bounds_0. }
    iPoseProof (read_concat_tail s _ _ _ first xs with "Hread Htail") as "#Hdest".
    iApply (wps_concat_copy with "Hcopy Hread HP Hfirst Hleft").
    iIntros "HP Hfirst Hleft".
    iApply (wps_concat_copy with "Hcopy Hdest [$HP $Hleft] Hlast Hright").
    iIntros "[HP Hleft] Hlast Hright".
    iApply ("Hnext" with "HP [Hfirst Hlast] Hleft Hright").
    rewrite /scan_bytes fmap_app heap_mapsto_app length_fmap. by iFrame.
  Qed.
End Copy.
