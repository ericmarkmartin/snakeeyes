From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ReferenceWrappers UCS4Widen
  UTF8FillFrame UTF8FillBuffer BytesWriterCleanup BytesWriterDrop BytesResizeFrame BytesResizeRow.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Failure.
  Context `{!refinedcG Σ}.

  (* The allocation result was stored in the buffer field even on
     failure. Py_CLEAR keeps either representation of the null value.
     The outer encoder can therefore drop the writer a second time. *)
  Lemma wps_growth_failure e w g f wr n data Err R :
    growth_entries e w g -∗ growth_locals f wr (Z.of_nat n) (Z.of_nat (length data)) -∗
    growth_header wr WriterSmall 512 -∗ growth_null wr -∗ writer_output wr data -∗ Err -∗
    WPs Goto "#19" {{ growth_blocks e g f, growth_post f (growth_result wr n data Err R) }}.
  Proof.
    iIntros "(_ & _ & _ & _ & _ & Hdrop) [Ha Hlocals]
      [(#Hbound & Hsmall & _) Hrest] (%raw & %Hnull & Hp) Hsrc Herr".
    destruct Hnull as [Ha Hv].
    writer_jump. writer_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iPoseProof (wp__PyBytesWriter_Dealloc _ _ _ _ _ (growth_null wr) Ha Hv
      with "Hdrop Hbound [] Hp []") as "Hcall".
    { iApply wp_if_precond_null. }
    { rewrite /writer_release bool_decide_false; last naive_solver.
      iIntros "Hp". iExists raw. by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "Hnull".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iApply (growth_done f wr (Z.of_nat n) (Z.of_nat (length data)) with "[$Ha $Hlocals]").
    iFrame "Hsrc". iLeft. iFrame "Hnull Herr". iSplit; first done.
    iFrame "Hrest". rewrite /writer_fields. by iFrame "∗ Hbound".
  Qed.
End Failure.
