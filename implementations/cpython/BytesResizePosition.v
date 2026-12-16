From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Binary.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell GCLinkFields UCS4Widen UTF8FillFrame
  UTF8FillBuffer BytesWriterDrop BytesWriterCleanup BytesResizeCode BytesResizeFrame
  BytesResizeRow BytesResizeString BytesResizeSize BytesResizeAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Position.
  Context `{!refinedcG Σ}.

  Lemma wps_growth_position e w g f wr n data Err R :
    (length data ≤ 512 < n)%nat -> growth_entries e w g -∗
    pointer_word (gf_writer f) wr -∗ pointer_word (gf_cursor f) (writer_end wr WriterSmall data) -∗
    gf_request f ↦|it_layout i64| -∗ gf_pos f ↦|it_layout i64| -∗ gf_dest f ↦|void*| -∗
    integer_field (gf_capacity f) i64 (Z.of_nat n) -∗
    growth_header wr WriterSmall 512 -∗ wr ↦|void*| -∗ writer_output wr data -∗
    growth_request g n Err R -∗
    WPs Goto "#1" {{ growth_blocks e g f, growth_post f (growth_result wr n data Err R) }}.
  Proof.
    iIntros (Hlen) "#Hentries Ha Hb Hc Hd Hk Hl
      [Hfields [Hcap [Harray Hover]]] Hp [Hsrc Hback] Hrequest".
    iPoseProof "Hentries" as "(_ & #Hsize & #Hstart & #Hbytes & _)".
    have Hrange : Z.of_nat (length data) < max_int i64.
    { change (Z.of_nat (length data) < 9223372036854775807). lia. }
    writer_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iPoseProof (wp__PyBytesWriter_GetSize _ _ _ _ wr WriterSmall data Hrange
      with "Hsize Hstart Hbytes Harray [$Hfields $Hsrc]") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "(%Hv & Harray & [(#Hbound & Hsmall & _) Hsrc])".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hd"). iIntros "Hd".
    iPoseProof (resize_member (gf_writer f) wr "use_small_buffer" ltac:(by eexists)
      with "Hbound") as "#Hflag".
    wps_bind. iApply wp_right_operand.
    iApply (wp_signed_cell with "Hflag Ha Hsmall"). iIntros (u Hu) "Ha Hsmall".
    iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iPoseProof (forget_word with "Hb") as "Hb".
    iApply (wps_growth_allocate e w g f wr n data Err R ltac:(lia) with
      "Hentries [$Ha $Hb $Hc $Hd $Hk $Hl] [Hsmall Hcap Harray Hover] Hp [$Hsrc $Hback] Hrequest").
    rewrite /growth_header /writer_fields /growth_flags. by iFrame "∗ Hbound".
  Qed.
End Position.
