From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UTF8FillBuffer BytesWriterDrop
  BytesWriterCleanup BytesResizeCode BytesResizeFrame BytesResizeRow BytesResizeString
  BytesResizeStore.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.

  Lemma wps_growth_allocate e w g f wr n data Err R :
    (length data ≤ n)%nat -> growth_entries e w g -∗
    growth_locals f wr (Z.of_nat n) (Z.of_nat (length data)) -∗
    growth_header wr WriterSmall 512 -∗ wr ↦|void*| -∗ writer_output wr data -∗
    growth_request g n Err R -∗
    WPs Goto "#10" {{ growth_blocks e g f, growth_post f (growth_result wr n data Err R) }}.
  Proof.
    iIntros (Hlen) "Hentries (Ha & Hb & Hc & Hd & Hk & Hl)
      [(#Hbound & Hsmall & _) [Hcap [Harray Hover]]] Hp Hsrc Hrequest".
    iPoseProof (resize_member (gf_writer f) wr "buffer" ltac:(by eexists) with "Hbound") as "#Hbuffer".
    have Heq : wr at{struct_bytes_writer}ₗ "buffer" = wr.
    { change (wr +ₗ 0 = wr). by rewrite shift_loc_0. }
    iEval (rewrite Heq) in "Hbuffer".
    writer_jump.
    iApply (wps_resize_flag (gf_writer f) wr "use_bytearray" false _ _ _ _ _ ltac:(by eexists)
      with "Hbound Ha Harray"). iIntros "Ha Harray".
    writer_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply @wp_value. simpl. iApply (wp_read_integer with "Hl"). iIntros (v Hv) "Hl".
    iPoseProof ("Hrequest" $! v with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hspace".
    wps_bind. iApply ("Hbuffer" with "Ha"). iIntros "Ha".
    iApply (wps_growth_store e w g f wr n data Err R r Hlen with
      "Hentries [$Ha $Hb $Hc $Hd $Hk $Hl] [Hsmall Hcap Harray Hover] Hp Hsrc Hspace").
    rewrite /growth_header /writer_fields /growth_flags. by iFrame "∗ Hbound".
  Qed.
End Allocate.
