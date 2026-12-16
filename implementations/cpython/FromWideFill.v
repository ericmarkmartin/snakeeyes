From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import MemCopyModel UnicodeUnit UnicodeClass UnicodeData
  UnicodeReadHit UnicodeResult UCS4Header UCS4Input UCS4Branch FromWideWord FromWideScanFrame
  FromWideFrame FromWideEntry FromWideClass FromWideAllocate FromWideDispatch
  FromWideRoom FromWideBranch FromWideStart FromWideLoops FromWideLong.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Fill.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition fw_library e width :=
    match width with LongWidth => fntbl_entry (fw_memcpy e) memcpy_body | _ => emp end%I.

  Lemma fw_select f byte :
    fw_workers f ⊣⊢ fw_convert (fw_slots f byte) ∗ fw_convert (fw_slots f (negb byte)).
  Proof. destruct byte; first done. apply bi.sep_comm. Qed.

  Lemma wps_fw_narrow e links r f byte p h path s Φ :
    let width := narrow_width byte in
    s ≠ [] -> has_layout_loc p (it_layout i32) -> Forall (fw_fit width) s ->
    data_entries (fw_data e) links path -∗ fw_record f p h s -∗ char_location h path width -∗
    p ↦ units Wide s -∗ native_room (data_pointer h path) width (length s) -∗
    fw_written e r f p h path width s Φ -∗
    WPs Goto (fw_label width) {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    intros width. iIntros (Hne Hp Hfit) "Hdata (Hargs & Hd & Hm & Hn & Hwork) Hloc Hsrc Hdst Hnext".
    iEval (rewrite (fw_select f byte)) in "Hwork". iDestruct "Hwork" as "[Ha Hb]".
    iApply (wps_fw_start _ _ _ _ byte _ _ _ _ _ Hne with "Hdata Hargs Hd Ha Hloc Hsrc").
    iIntros "Hargs Hd Hcursors Hloc Hsrc".
    iApply (wps_fw_loops _ _ _ byte _ _ _ _ Hne Hp Hfit with "Hcursors Hsrc Hdst").
    iIntros "Ha Hsrc Hdst".
    iApply ("Hnext" with "[$Hargs $Hd $Hm $Hn Ha Hb] Hloc Hsrc Hdst").
    rewrite (fw_select f byte). by iFrame.
  Qed.

  Lemma wps_fw_convert e links r f p h path s Φ :
    fw_regular s -> valid_text s -> has_layout_loc p (it_layout i32) ->
    character_count s ≤ allocation_limit (fw_class s) ->
    fw_library e (fw_width s) -∗ data_entries (fw_data e) links path -∗
    fw_record f p h s -∗ char_location h path (fw_width s) -∗
    p ↦ units Wide s -∗ native_room (data_pointer h path) (fw_width s) (length s) -∗
    fw_written e r f p h path (fw_width s) s Φ -∗
    WPs Goto (fw_label (fw_width s)) {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hreg Hvalid Hp Hbound) "Hlib Hdata Hrecord Hloc Hsrc Hdst Hnext".
    have Hne : s ≠ [] by intros ->.
    have Hfit := fw_fits _ Hvalid.
    destruct (fw_width s) eqn:Hwidth.
    - by iApply (wps_fw_narrow _ _ _ _ true _ _ _ _ _ Hne Hp Hfit
        with "Hdata Hrecord Hloc Hsrc Hdst Hnext").
    - by iApply (wps_fw_narrow _ _ _ _ false _ _ _ _ _ Hne Hp Hfit
        with "Hdata Hrecord Hloc Hsrc Hdst Hnext").
    - have [Hi Hu] := fw_copy_size _ Hreg Hbound Hwidth.
      by iApply (wps_fw_long _ _ _ _ _ _ _ _ _ Hvalid Hi Hu
        with "Hlib Hdata Hrecord Hloc Hsrc Hdst Hnext").
  Qed.

  Definition fw_payload h path s :=
    (ucs_header h path (fw_width s) (character_count s) ∗
      data_pointer h path ↦ native_units (fw_width s) s)%I.

  Theorem wps_fw_fill e links l r f p h path s Φ :
    fw_regular s -> valid_text s -> has_layout_loc p (it_layout i32) ->
    character_count s ≤ allocation_limit (fw_class s) ->
    result_entries e l -∗ fw_library e (fw_width s) -∗ data_entries (fw_data e) links path -∗
    fw_record f p h s -∗ ucs_header h path (fw_width s) (character_count s) -∗
    p ↦ units Wide s -∗ native_room (data_pointer h path) (fw_width s) (length s) -∗
    (fw_payload h path s -∗ Φ (val_of_loc h)) -∗
    WPs Goto "#6" {{ fw_blocks e r f, fw_post f (λ v, p ↦ units Wide s ∗ Φ v) }}.
  Proof.
    iIntros (Hreg Hvalid Hp Hbound)
      "#Hresult Hlib Hdata (Hargs & Hd & Hrest) [Hloc Hlen] Hsrc Hdst Hnext".
    iPoseProof "Hresult" as "(_ & _ & #Hkind)".
    iApply (wps_fw_dispatch with "Hkind Hd Hloc"). iIntros "Hd Hloc".
    iApply (wps_fw_convert _ _ _ _ _ _ _ _ _ Hreg Hvalid Hp Hbound with
      "Hlib Hdata [$Hargs $Hd $Hrest] Hloc Hsrc Hdst").
    iIntros "Hrecord Hloc Hsrc Hdst".
    iApply (wps_fw_result e l r f p h s path _ Hreg Hvalid with "Hresult Hrecord [$Hloc $Hlen]").
    iIntros "Hheader". iFrame "Hsrc". by iApply ("Hnext" with "[$Hheader $Hdst]").
  Qed.
End Fill.
