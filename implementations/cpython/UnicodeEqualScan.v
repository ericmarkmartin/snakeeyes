From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask ASCIIPrefix
  UCS4Start UCS4Widen UnicodeClass UnicodeRegisters UnicodeJoinSource UnicodeLocalRead UnicodeUTF8EqualCode
  UnicodeEqualFrame UnicodeEqualFast UnicodeEqualBounds UnicodeEqualGuard UnicodeEqualRange
  UnicodeEqualLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Scan.
  Context `{!refinedcG Σ}.

  Lemma ue_signed k n :
    integer_field k i64 n -∗ ⌜n ∈ i64⌝.
  Proof.
    iIntros "(_ & %v & %Hv & _)". iPureIntro. exact (val_to_Z_in_range _ _ _ Hv).
  Qed.

  (* Construct both cursors from the actual input argument. The
     accepted size guard supplies nonemptiness, even for a zero
     length Python object. No C-string terminator is assumed. *)
  Lemma ue_scan e p x s q β bs :
    valid_text s ->
    unicode_access (ue_kind e) (ue_data e) p (class_kind (ui_class x)) (ui_payload p x)
      (uj_source p x) -∗
    unicode_indexed (ue_read e) p x s (uj_source p x) -∗
    fntbl_entry (ue_surrogate e) impl_Py_UNICODE_IS_SURROGATE -∗
    ue_scalar e p x s q β bs.
  Proof.
    intros Hvalid. iIntros "[#Hkind #Hdata] #Hread #Hfn !>" (a b c f Φ Hguard).
    iIntros "Ha Hb Hc Hn (Hk & Hd & Hi & Hch & Hstart & Hend) Hs Hraw Hnext".
    have [Hlt _] := ue_pass _ _ Hguard. rewrite length_fmap in Hlt.
    iDestruct (ue_signed with "Hn") as %Hn. iDestruct (ue_signed with "Hc") as %Hsize.
    rewrite /character_count length_fmap in Hsize.
    have Hr : ue_range bs 0 by split; [split; lia|done].
    iDestruct (ue_bounds _ _ _ _ (Nat.le_refl _) with "Hraw") as "#Hbound".
    have Hoffset : (q offset{it_layout u8}ₗ character_count (byte_val <$> bs)) =
        ue_at q (length bs) by rewrite /character_count length_fmap offset_loc_sz1.
    iEval (rewrite -Hoffset) in "Hbound".
    ue_go. iApply (wps_ucs_mirror with "Hb Hstart"). iIntros "Hb Hstart".
    wps_bind. iApply wp_left_operand.
    iPoseProof (read_ue_unsigned c (character_count (byte_val <$> bs))
      ltac:(apply Nat2Z.is_nonneg)) as "#Hcast".
    iApply ("Hcast" with "Hc"). iIntros (v Hv) "Hc".
    iApply wp_right_operand. iApply (read_cursor with "Hstart"). iIntros "Hstart".
    iApply (wp_ptr_offset _ _ q _ _ _ with "Hbound"); [apply val_to_of_loc|exact Hv|].
    iNext. rewrite Hoffset. iApply (wps_set_word with "Hend"). iIntros "Hend".
    iApply (wps_unicode_side with "[$Hkind $Hdata] Ha [$Hk $Hd] Hs").
    iIntros "Ha Hside Hs".
    iApply (wps_set_cast _ _ _ 0 with "Hi"); [done|done|]. iIntros "Hi".
    iApply (wps_ue_loop _ _ _ _ _ _ _ _ _ _ _ s 0%nat _ _ Hvalid Hn
      ltac:(done) (Nat.le_0_l _) Hr with "Hread Hfn Hn Hside Hi Hch [Hstart Hend Hraw] Hs").
    { rewrite /ue_span /ue_range_cells /ue_at Nat2Z.inj_0 shift_loc_0. by iFrame. }
    by iApply ("Hnext" with "Ha Hb Hc").
  Qed.
End Scan.
