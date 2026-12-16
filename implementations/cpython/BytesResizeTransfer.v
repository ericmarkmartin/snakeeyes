From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells SequenceCheck BufferStorage
  UTF8FillFrame UTF8FillBuffer BytesWriterCleanup BytesWriterArea BytesWriterDrop
  BytesResizeFrame BytesResizeRow BytesResizeString BytesResizeCopy BytesResizeFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Transfer.
  Context `{!refinedcG Σ}.

  Lemma wps_growth_transfer e w g f wr n data owner t Err R :
    (length data ≤ n)%nat -> owner ≠ NULL_loc -> growth_entries e w g -∗
    growth_locals f wr (Z.of_nat n) (Z.of_nat (length data)) -∗
    growth_header wr WriterSmall 512 -∗ writer_owner wr (WriterPrivate owner t) -∗
    writer_output wr data -∗ byte_block (owner +ₗ 32) n -∗ R owner t -∗
    WPs Goto "#14" {{ growth_blocks e g f, growth_post f (growth_result wr n data Err R) }}.
  Proof.
    iIntros (Hlen Howner) "#Hentries (Ha & Hb & Hc & Hd & Hk & Hl)
      [(#Hbound & Hsmall & _) [Hcap [Harray Hover]]] Howner Hsrc Hdst HR".
    iPoseProof "Hentries" as "(_ & _ & _ & #Hbytes & #Hcopy & _)".
    writer_jump.
    iApply (wps_resize_flag (gf_writer f) wr "use_bytearray" false _ _ _ _ _ ltac:(by eexists)
      with "Hbound Ha Harray"). iIntros "Ha Harray".
    writer_jump. wps_bind.
    iDestruct "Howner" as "(Hptr & #Hobj & Htype)".
    iApply (wp_resize_bytes_ptr with "Hbytes Hbound Ha Hobj Hptr"). iIntros "Ha Hptr".
    iApply (wps_store _ _ _ PtrOp with "Hk"); first apply val_of_loc_n_length.
    iIntros (Hk) "Hk". writer_jump.
    iApply (wps_growth_copy _ _ _ _ _ _ _ _ _ Hlen with
      "Hcopy Hbound [$Hk] Ha Hd Hsrc Hdst"); first done.
    iIntros "Hk Ha Hd Hsrc Hfilled".
    iApply (wps_growth_finish e w g f wr n data owner t Err R Howner with
      "Hentries [$Ha $Hb $Hc $Hd $Hk $Hl] [Hsmall Hcap Harray Hover] [$Hptr $Hobj $Htype] Hsrc Hfilled HR").
    rewrite /growth_header /writer_fields /growth_flags. by iFrame "∗ Hbound".
  Qed.

  (* With pos == 0 the generated code skips both the accessor and
     memcpy. This is the branch used by the Latin-1 encoder. *)
  Lemma wps_growth_have_bytes e w g f wr n data owner t Err R :
    (length data ≤ n)%nat -> owner ≠ NULL_loc -> growth_entries e w g -∗
    growth_locals f wr (Z.of_nat n) (Z.of_nat (length data)) -∗
    growth_header wr WriterSmall 512 -∗ writer_owner wr (WriterPrivate owner t) -∗
    writer_output wr data -∗ byte_block (owner +ₗ 32) n -∗ R owner t -∗
    WPs Goto "#20" {{ growth_blocks e g f, growth_post f (growth_result wr n data Err R) }}.
  Proof.
    iIntros (Hlen Howner) "Hentries (Ha & Hb & Hc & Hd & Htail) Hheader Howner Hsrc Hdst HR".
    writer_jump. writer_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hd"). iIntros (v Hv) "Hd".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_ne _ _ _ _ 0 _ Hv); first done. iNext.
    destruct data as [|x data].
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. writer_jump.
      iPoseProof (writer_filled_empty with "Hdst") as "Hdst".
      by iApply (wps_growth_finish e w g f wr n [] owner t Err R Howner with
        "Hentries [$Ha $Hb $Hc $Hd $Htail] Hheader Howner Hsrc Hdst HR").
    - rewrite bool_decide_true; last by rewrite length_cons; lia.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_growth_transfer e w g f wr n (x :: data) owner t Err R Hlen Howner with
        "Hentries [$Ha $Hb $Hc $Hd $Htail] Hheader Howner Hsrc Hdst HR").
  Qed.
End Transfer.
