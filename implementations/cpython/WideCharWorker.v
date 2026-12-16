From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells MemCopyModel UnicodeUnit UnicodeData
  UnicodeReadHit UCS4Input UCS4Room UCS4Widen UCS4Arithmetic UCS4Branch UCS4Start
  WideCharFrame WideCharStorage WideCharRoute WideCharBranch WideCharLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma wc_begin_lookup e f byte :
  wide_blocks e f !! wc_begin byte =
    Some (Val (wf_cursor f byte) <-{PtrOp}
      UnOp (CastOp PtrOp) PtrOp (wc_source e (wf_text f)); Goto (wc_loop byte))%E.
Proof. by destruct byte. Qed.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition wc_library e width :=
    match width with LongWidth => fntbl_entry (wc_memcpy e) memcpy_body | _ => emp end%I.

  Definition wc_entries e links path width :=
    (fntbl_entry (wc_copy e) (wide_worker e) ∗ data_entries (wc_data e) links path ∗
     wc_library e width)%I.

  Definition wc_output h path width p q s Φ :=
    (char_location h path width -∗ data_pointer h path ↦{q} native_units width s -∗
     p ↦ units Wide s -∗ Φ VOID)%I.

  Lemma wps_wc_narrow e links f byte h path p q s Φ :
    let width := narrow_width byte in
    has_layout_loc (data_pointer h path) (it_layout (unit_type width)) ->
    Forall (λ c, c ∈ unit_type width) s -> valid_text s ->
    data_entries (wc_data e) links path -∗ wide_args f h p (character_count s) -∗
    wide_space f byte -∗ wide_space f (negb byte) -∗
    char_location h path width -∗ data_pointer h path ↦{q} native_units width s -∗
    ucs_room p (length s) -∗ wc_output h path width p q s Φ -∗
    WPs Goto (wc_begin byte) {{ wide_blocks e f, wide_post f Φ }}.
  Proof.
    intros width. iIntros (Hd Hfit Hvalid) "Hdata (Ha & Hp & Hn) [Hi Hsaved] Hrest
      Hloc Hsrc Hdst Hnext".
    iApply (wps_goto _ _ _ _ (wc_begin_lookup e f byte)). iNext. wps_bind. iApply wp_operand.
    iApply (wp_wc_source with "Hdata Ha Hloc"). iIntros "Ha Hloc".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_set_word with "Hi"). iIntros "Hi".
    iApply (wps_wc_loop _ _ byte _ _ _ _ _ Hd Hfit Hvalid with "Hi Hp Hn Hsaved Hsrc Hdst").
    iIntros "Hspace Hp Hn Hsrc Hdst".
    iApply (wps_goto _ _ _ (Return (Val VOID))); first by destruct byte. iNext.
    iDestruct (forget_word with "Ha") as "Ha". iApply wps_return.
    iSpecialize ("Hnext" with "Hloc Hsrc Hdst"). destruct byte; by iFrame.
  Qed.

  Lemma wps_wc_long e links f h path p q s Φ :
    valid_text s ->
    data_entries (wc_data e) links path -∗ fntbl_entry (wc_memcpy e) memcpy_body -∗
    wide_args f h p (character_count s) -∗ wide_space f true -∗ wide_space f false -∗
    char_location h path LongWidth -∗ data_pointer h path ↦{q} native_units LongWidth s -∗
    ucs_room p (length s) -∗ wc_output h path LongWidth p q s Φ -∗
    WPs Goto "#16" {{ wide_blocks e f, wide_post f Φ }}.
  Proof.
    iIntros (Hvalid) "Hdata Hcopy (Ha & Hp & Hn) Hbyte Hshort Hloc Hsrc Hdst Hnext".
    iDestruct (ucs_room_range with "Hdst") as %Hfits.
    iDestruct "Hdst" as "(_ & %old & %Hlen & Hdst)".
    wide_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply (wp_wc_source with "Hdata Ha Hloc"). iIntros "Ha Hloc".
    iApply (wp_ucs_bytes _ (character_count s) _ Hfits with "Hn"). iIntros (v Hv) "Hn".
    have Hsize : length old = length (units UCS4 s) by rewrite units_length.
    rewrite -ucs_byte_count in Hv.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hsize Hv with "Hcopy Hdst Hsrc") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_word with "Hp") as "Hp".
    iDestruct (forget_integer with "Hn") as "Hn".
    iApply wps_return. iFrame "Ha Hp Hn Hbyte Hshort".
    iApply ("Hnext" with "Hloc Hsrc [Hdst]"). by rewrite (wchar_bytes _ Hvalid).
  Qed.

  Theorem wp_unicode_copy_as_widechar e links h path width p v q s Φ :
    val_to_Z v i64 = Some (character_count s) ->
    has_layout_loc (data_pointer h path) (it_layout (unit_type width)) ->
    Forall (λ c, c ∈ unit_type width) s -> valid_text s ->
    wc_entries e links path width -∗ loc_in_bounds h 40 -∗
    char_location h path width -∗ data_pointer h path ↦{q} native_units width s -∗
    ucs_room p (length s) -∗ wc_output h path width p q s Φ -∗
    WP wide_transfer (wc_copy e) h p v {{ Φ }}.
  Proof.
    iIntros (Hv Hd Hfit Hvalid) "(Hfn & Hdata & Hlib) #Hb Hloc Hsrc Hdst Hnext".
    iApply (wp_wide_frame _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f) "(Ha & Hp & Hn) Hbyte Hshort".
    iApply (wps_wc_arm with "Hb Ha Hloc"). iIntros "Ha Hloc".
    destruct width.
    - by iApply (wps_wc_narrow _ _ _ true _ _ _ _ _ _ Hd Hfit Hvalid
        with "Hdata [$Ha $Hp $Hn] Hbyte Hshort Hloc Hsrc Hdst Hnext").
    - by iApply (wps_wc_narrow _ _ _ false _ _ _ _ _ _ Hd Hfit Hvalid
        with "Hdata [$Ha $Hp $Hn] Hshort Hbyte Hloc Hsrc Hdst Hnext").
    - by iApply (wps_wc_long _ _ _ _ _ _ _ _ _ Hvalid
        with "Hdata Hlib [$Ha $Hp $Hn] Hbyte Hshort Hloc Hsrc Hdst Hnext").
  Qed.
End Copy.
