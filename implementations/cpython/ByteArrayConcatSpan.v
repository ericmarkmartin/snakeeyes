From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells TruthOps ASCIIMask
  UCS4Widen BufferStorage MemCopyModel ByteArrayConcatCode ByteArrayConcatLength.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ac_source (p : loc) := (use{PtrOp} ((Val p) at{struct_opaque_buffer} "buf"))%E.
Definition ac_amount p := UnOp (CastOp (IntOp u64)) (IntOp i64) (ac_read p).

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (bs : list byte).

  (* Source fractions may be split from a single buffer. The destination
     is separate. A memcpy of length zero still requires a valid source. *)
  Definition ac_span p (origin : Qp * loc) bs :=
    (ac_length p (Z.of_nat (length bs)) ∗ pointer_word p origin.2 ∗
      origin.2 ↦{origin.1} scan_bytes bs)%I.

  Lemma wp_ac_source p src Φ :
    loc_in_bounds p 80 -∗ pointer_word p src -∗
    (pointer_word p src -∗ Φ (val_of_loc src)) -∗ WP ac_source p {{ Φ }}.
  Proof.
    iIntros "#Hp Hsrc Hnext". rewrite /ac_source. wp_bind.
    iApply (wp_get_member _ _ p struct_opaque_buffer with "Hp"); [apply val_to_of_loc|by eexists|].
    iNext. have Heq : p at{struct_opaque_buffer}ₗ "buf" = p by rewrite /GetMemberLoc /= shift_loc_0.
    rewrite Heq. by iApply (read_cursor with "Hsrc").
  Qed.

  Lemma wp_ac_amount p n Φ :
    ac_length p (Z.of_nat n) -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat n)⌝ -∗ ac_length p (Z.of_nat n) -∗ Φ v) -∗
    WP ac_amount p {{ Φ }}.
  Proof.
    iIntros "Hlen Hnext". rewrite /ac_amount. iApply wp_operand.
    iApply (wp_ac_length with "Hlen"). iIntros (v Hv) "Hlen".
    have Hrange : Z.of_nat n ∈ u64.
    { have Hsize := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ Z.of_nat n ≤ 2^63-1) in Hsize.
      change (0 ≤ Z.of_nat n ≤ 2^64-1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hrange). iIntros (u Hu).
    by iApply ("Hnext" with "[] Hlen").
  Qed.

  Lemma wp_ac_copy api p P dest dst origin bs Φ :
    fntbl_entry api memcpy_body -∗ reads_ptr P dest dst -∗
    P -∗ byte_block dst (length bs) -∗ ac_span p origin bs -∗
    (P -∗ dst ↦ scan_bytes bs -∗ ac_span p origin bs -∗ Φ (val_of_loc dst)) -∗
    WP Call (Val api) [dest; ac_source p; ac_amount p] {{ Φ }}.
  Proof.
    iIntros "Hcopy #Hdst HP (%old & %Hlen & Hraw) Hspan Hnext".
    iDestruct "Hspan" as "([#Hp Hlen] & Hsrc & Hbytes)".
    iApply wp_call_bind. iApply @wp_value. simpl. iApply ("Hdst" with "HP"). iIntros "HP".
    iApply (wp_ac_source with "Hp Hsrc"). iIntros "Hsrc".
    iApply (wp_ac_amount with "[$Hp $Hlen]"). iIntros (u Hu) "Hlen".
    have Hbytes : length old = length (scan_bytes bs) by rewrite /scan_bytes length_fmap.
    have Hcount : val_to_Z u u64 = Some (Z.of_nat (length (scan_bytes bs)))
      by rewrite /scan_bytes length_fmap.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hbytes Hcount with "Hcopy Hraw Hbytes") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Hraw & Hbytes)".
    iApply ("Hnext" with "HP Hraw"). by iFrame.
  Qed.
End Copy.
