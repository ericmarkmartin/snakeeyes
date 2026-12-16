From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UTF8FillFrame UTF8FillBuffer
  BytesWriterCleanup BytesWriterArea BytesWriterDrop BytesResizeCode BytesResizeFrame
  BytesResizeRow BytesResizeString BytesResizeEnd.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.

  (* Switching out of small-buffer mode comes after the prefix has
     been copied. The new start plus the old length points into the
     unused suffix of the allocated block. *)
  Lemma wps_growth_finish e w g f wr n data owner t Err R :
    owner ≠ NULL_loc -> growth_entries e w g -∗
    growth_locals f wr (Z.of_nat n) (Z.of_nat (length data)) -∗
    growth_header wr WriterSmall 512 -∗ writer_owner wr (WriterPrivate owner t) -∗
    writer_output wr data -∗ writer_filled (owner +ₗ 32) n data -∗ R owner t -∗
    WPs Goto "#13" {{ growth_blocks e g f, growth_post f (growth_result wr n data Err R) }}.
  Proof.
    iIntros (Howner) "(_ & _ & Hstart & Hbytes & _) [Ha Hlocals]
      [(#Hbound & Hsmall & _) Hrest] Howner Hsrc (%Hn & Hdata & %tail & %Htail & Htail) HR".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Htail") as "#Hend".
    iPoseProof (forget_integer with "Hsmall") as "Hsmall".
    iPoseProof (resize_member (gf_writer f) wr "use_small_buffer" ltac:(by eexists)
      with "Hbound") as "#Hflag".
    writer_jump. wps_bind. iApply ("Hflag" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ 0 with "Hsmall"); first done. iIntros "Hsmall".
    iApply (wps_growth_return e g f wr (WriterPrivate owner t) (Z.of_nat n)
      (Z.of_nat (length data)) 512 with "Hstart Hbytes [$Ha $Hlocals]
      [Hsmall Howner Hrest] Hend").
    { iFrame "Hrest". rewrite /writer_fields. by iFrame "∗ Hbound". }
    iIntros "Hheader". iFrame "Hsrc". iRight. iExists owner, t. iFrame "Hheader HR".
    iSplit; first done. iSplit; first done. iFrame "Hdata". iExists tail. by iFrame.
  Qed.
End Finish.
