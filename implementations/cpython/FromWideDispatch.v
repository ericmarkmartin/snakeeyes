From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Unary Stack Branch WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeCharCode UnicodeUnit UnicodeData
  UnicodeReadHit UnicodeState UnicodeClass UnicodeResult CharKind UCS4Header
  FromWideWord FromWideScanFrame FromWideFrame FromWideEntry FromWideClass FromWideAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fw_targets := [Goto "#8"; Goto "#9"; Goto "#10"].
Definition fw_cases : gmap Z nat := <[1 := 0%nat]> (<[2 := 1%nat]> (<[4 := 2%nat]> ∅)).
Definition fw_label width :=
  match width with ByteWidth => "#12" | ShortWidth => "#16" | LongWidth => "#10" end.

Definition fw_pointer (api a : loc) :=
  UnOp (CastOp PtrOp) PtrOp
    (Call (Val api) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E]).

Section Dispatch.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_fw_dispatch e r f h path width Φ :
    fntbl_entry (fw_kind e) impl_snakeeyes_unicode_kind -∗
    pointer_word (ff_dst f) h -∗ char_location h path width -∗
    (pointer_word (ff_dst f) h -∗ char_location h path width -∗
      WPs Goto (fw_label width) {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto "#6" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros "Hkind [%Ha Ha] (%bits & %Hbits & Hstate & Hfields) Hnext".
    fw_jump r. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_kind_state with "Hkind Hstate") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hstate]". rewrite Hbits in Hv.
    iSpecialize ("Hnext" with "[$Ha] [Hstate Hfields]"); first done.
    { iExists bits. by iFrame. }
    iApply (wps_switch _ _ _ _ fw_targets (Goto "#14") fw_cases _ Hv).
    { destruct width; intros i Hi; vm_compute in Hi; injection Hi as <-; by eexists. }
    destruct width; last done.
    all: fw_jump r; done.
  Qed.

  (* Each switch arm first computes a destination from the same
     header that was loaned to the kind test. *)
  Lemma wp_fw_pointer api links a h path width Φ :
    data_entries api links path -∗ pointer_word a h -∗ char_location h path width -∗
    (pointer_word a h -∗ char_location h path width -∗ Φ (val_of_loc (data_pointer h path))) -∗
    WP fw_pointer api a {{ Φ }}.
  Proof.
    iIntros "Hdata [%Ha Ha] (%bits & %Hbits & Hstate & Hfields) Hnext".
    rewrite /fw_pointer. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyUnicode_DATA with "Hdata Hstate Hfields") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (d) "(-> & Hstate & Hfields)".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply ("Hnext" with "[$Ha] [Hstate Hfields]"); first done. iExists bits. by iFrame.
  Qed.

  Lemma wps_fw_result e l r f p h s path Φ :
    fw_regular s -> valid_text s ->
    result_entries e l -∗ fw_record f p h s -∗ ucs_header h path (fw_width s) (character_count s) -∗
    (ucs_header h path (fw_width s) (character_count s) -∗ Φ (val_of_loc h)) -∗
    WPs Goto "#7" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hreg Hvalid) "Hentries (Hargs & [%Ha Ha] & Hrest) Hheader Hnext".
    fw_jump r. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_unicode_result_uncached _ _ _ _ _ _ (fw_positive _ Hreg)
      (fw_uncached _ Hreg Hvalid) with "Hentries Hheader") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[-> Hheader]". iApply wps_return.
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    by iApply (fw_forget with "Hargs [$Ha $Hrest] (Hnext Hheader)").
  Qed.
End Dispatch.
