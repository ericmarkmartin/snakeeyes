From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text.
From SnakeEyes.CAPI Require Import Indexed Stack Branch.
From SnakeEyes.CPython Require Import UnicodeCharCode UnicodeReadCode UnicodeState
  UnicodeData UnicodeUnit UnicodeFetch UnicodeReadFrame UnicodeReadBounds CharKind TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Payload.
  Context `{!refinedcG Σ}.

  Definition char_entries e links path :=
    (data_entries (cr_data e) links path ∗
      fntbl_entry (cr_kind e) impl_snakeeyes_unicode_kind ∗
      fntbl_entry (cr_fetch e) impl_PyUnicode_READ)%I.

  Definition char_location p path width :=
    (∃ n, ⌜kind_bits n = unit_kind width⌝ ∗ state_byte p n ∗ data_fields p n path)%I.

  (* All calls in this basic block are linked. The state byte used by
     PyUnicode_DATA is returned before the subsequent kind lookup. *)
  Lemma wps_char_fetch e links f p iv i path width c (Φ : val -> iProp Σ) :
    crf_layout f -> val_to_Z iv i64 = Some i ->
    crf_args f p iv -∗ crf_locals f -∗ char_entries e links path -∗
    char_location p path width -∗ code_unit (data_pointer p path) width i c -∗
    (∀ v, ⌜val_to_Z v u32 = Some c⌝ -∗ char_location p path width -∗
      code_unit (data_pointer p path) width i c -∗ Φ v) -∗
    WPs Goto "#2" {{ char_blocks e f, crf_post f p iv Φ }}.
  Proof.
    iIntros ([Ha Hj] Hi) "[Ha Hj] [Hk Hd] (Hdata & Hkind & Hread) Hlocation Hunit Hnext".
    iDestruct "Hlocation" as (n Hwidth) "[Hstate Hfields]".
    read_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyUnicode_DATA with "Hdata Hstate Hfields") as "Hptr".
    iApply (wp_wand with "Hptr"). iIntros (d) "(%Heq & Hstate & Hfields)". subst d.
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_kind_state with "Hkind Hstate") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (k) "[%Hkv Hstate]".
    rewrite Hwidth in Hkv.
    iApply (wps_store _ _ _ (IntOp i32) with "Hk"); first exact (val_to_Z_length _ _ _ Hkv).
    iIntros (Hk) "Hk". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Hk Hkv with "Hk"). iIntros "Hk".
    iApply (wp_integer_cast _ _ _ _ _ Hkv); first exact (val_to_Z_in_range _ _ _ Hkv).
    iIntros (kv Hcast). iApply wp_operand. iApply (wp_ptr_local _ _ _ Hd with "Hd").
    iIntros "Hd". iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_int_local _ _ _ _ _ Hj Hi with "Hj"). iIntros "Hj".
    iPoseProof (wp_PyUnicode_READ _ _ _ _ _ _ _ Hcast Hi with "Hread Hunit") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "[%Hr Hunit]". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    iPoseProof (forget_int _ _ _ _ Hk Hkv with "Hk") as "Hk".
    rewrite /crf_post /crf_args /crf_locals. iFrame "Ha Hj Hk Hd".
    iApply ("Hnext" with "[] [Hstate Hfields] Hunit"); first done.
    iExists n. by iFrame.
  Qed.

  Theorem wp_char_hit e links api p iv i s path width c :
    val_to_Z iv i64 = Some i -> at_index s i = Some c ->
    fntbl_entry api (char_read_body e) -∗ char_checks e -∗ char_shape p s -∗
    char_entries e links path -∗ char_location p path width -∗
    code_unit (data_pointer p path) width i c -∗
    WP call_index api p iv {{ v,
      ⌜val_to_Z v u32 = Some c⌝ ∗ char_shape p s ∗ char_location p path width ∗
      code_unit (data_pointer p path) width i c }}.
  Proof.
    iIntros (Hi Hhit) "Hfn Hchecks Hshape Hentries Hloc Hunit".
    iApply (wp_char_checked _ _ _ _ _ _ _ Hi with "Hfn Hchecks Hshape").
    iIntros (f Hf) "Hargs Hlocals Hshape". rewrite Hhit.
    iApply (wps_char_fetch _ _ _ _ _ _ _ _ _ _ Hf Hi
      with "Hargs Hlocals Hentries Hloc Hunit").
    iIntros (v Hv) "Hloc Hunit". by iFrame.
  Qed.
End Payload.
