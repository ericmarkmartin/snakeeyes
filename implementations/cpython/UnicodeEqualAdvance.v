From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells UCS4Start UCS4Widen
  UnicodeEqualFrame UnicodeEqualEncoding UnicodeEqualRange UnicodeEqualBlocks.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma ue_advance_offset q i n :
  (ue_at q i offset{it_layout u8}ₗ Z.of_nat n) = ue_at q (i + n).
Proof. by rewrite /ue_at offset_loc_sz1 // shift_loc_assoc Nat2Z.inj_add. Qed.

Section Advance.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  (* An accepted comparison can advance exactly to the end of the
     allocation. This never requires another byte past that pointer. *)
  Lemma wps_ue_advance e a b c f q β bs i w Φ :
    (i + ue_count w ≤ length bs)%nat ->
    ue_span (f "s") (f "ends") q β bs i -∗
    (ue_span (f "s") (f "ends") q β bs (i + ue_count w) -∗
      WPs Goto "#7" {{ ue_blocks e a b c f, Φ }}) -∗
    WPs Goto (ue_accept_at w) {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hroom) "(Hs & Hend & Hbytes) Hnext".
    iDestruct (ue_bounds _ _ _ _ Hroom with "Hbytes") as "#Hbound".
    iEval (rewrite -ue_advance_offset) in "Hbound".
    iApply wps_goto; first apply ue_accept_lookup. iNext.
    iApply wps_goto; first apply ue_advance_lookup. iNext.
    rewrite /ue_advance_block. wps_bind. iApply wp_right_operand.
    iApply (read_cursor with "Hs"). iIntros "Hs".
    iApply (wp_ptr_offset _ _ (ue_at q i) _ _ (Z.of_nat (ue_count w)) with "Hbound");
      [apply val_to_of_loc|by destruct w|].
    iNext. rewrite ue_advance_offset. iPoseProof (forget_word with "Hs") as "Hs".
    iApply (wps_set_word with "Hs"). iIntros "Hs".
    by iApply ("Hnext" with "[$Hs $Hend $Hbytes]").
  Qed.
End Advance.
