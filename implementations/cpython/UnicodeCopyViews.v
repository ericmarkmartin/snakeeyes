From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import MemCopyModel UnicodeClass UnicodeRecord UnicodePayload
  UnicodeState CharKind UnicodeData UnicodeJoinProbe UnicodeJoinSource
  UnicodeCopyCode UnicodeCopyFrame UnicodeCopyRegisters.
Require SnakeEyes.CPython.UnicodeCharCode.

Section Views.
  Context `{!refinedcG Σ}.

  Definition cc_entries api e links x c :=
    (fntbl_entry api (impl__PyUnicode_FastCopyCharacters (cc_worker e)) ∗
      fntbl_entry (cc_worker e) (cc_body e) ∗
      fntbl_entry (cc_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
      data_entries (cc_data e) links (ui_path x) ∗
      data_entries (cc_data e) links (CompactData (class_ascii c)) ∗
      fntbl_entry (cc_memcpy e) memcpy_body)%I.

  Definition cc_header p x :=
    (state_byte p (ui_bits x) ∗ data_fields p (ui_bits x) (ui_path x))%I.

  Lemma cc_source e links p x :
    ui_shape x ->
    fntbl_entry (cc_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    data_entries (cc_data e) links (ui_path x) -∗
    cc_view e p (class_kind (ui_class x)) (ui_payload p x) (cc_header p x).
  Proof.
    iIntros ([_ [Hkind _]]) "Hkind Hdata". iSplitL "Hkind".
    - iApply (uj_access _ (state_byte p (ui_bits x)) with "[] [Hkind]").
      + iIntros "!> [Hstate Hfields]". iFrame "Hstate". iIntros "Hstate". by iFrame.
      + by iApply (uj_width _ _ _ _ Hkind with "Hkind").
    - by iApply (uj_data with "Hdata").
  Qed.

  Lemma cc_target e links r c n :
    fntbl_entry (cc_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    data_entries (cc_data e) links (CompactData (class_ascii c)) -∗
    cc_view e r (class_kind c) (new_start r c) (initialized_record r c n).
  Proof.
    iIntros "Hkind Hdata". iSplitL "Hkind".
    - iApply (uj_width_from _ _ (class_state c) c _ with "[] Hkind");
        [by destruct c|iApply state_access_initialized].
    - by iApply (read_initialized_data with "Hdata").
  Qed.
End Views.
