From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import GenericZero MemSetModel UTF8FillFrame BytesWriterCode
  BytesWriterRow.

Local Open Scope string_scope.

Section Init.
  Context `{!refinedcG Σ}.

  (* The release build clears only the fixed prefix. No assumption
     about the old stack bytes or the small array is needed. *)
  Theorem wp__PyBytesWriter_Init api zero wr :
    fntbl_entry api (impl__PyBytesWriter_Init zero) -∗ zero_block zero -∗ writer_slot wr -∗
    WP call_ptr api wr {{ _, writer_initial wr }}.
  Proof.
    iIntros "Hfn #Hz Hslot".
    iDestruct (open_writer with "Hslot") as (data Hlen) "[Hdata Hnext]".
    iApply (wp_unary _ _ "writer" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    do 2 (iApply @wp_value; simpl).
    iPoseProof ("Hz" $! wr (i2v 36 u64) data with "[] Hdata") as "Hcall"; first by rewrite Hlen.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hdata". rewrite Hlen.
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). by iApply "Hnext".
  Qed.

  Lemma wp_init_bytes api zero wr :
    fntbl_entry api (impl__PyBytesWriter_Init zero) -∗ fntbl_entry zero memset_body -∗
    writer_slot wr -∗ WP call_ptr api wr {{ _, writer_initial wr }}.
  Proof.
    iIntros "Hfn Hzero Hslot".
    iApply (wp__PyBytesWriter_Init with "Hfn [Hzero] Hslot"). by iApply wp_zero_block.
  Qed.
End Init.
