From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Widen UTF8FillCode
  UTF8FillFrame UTF8FillBuffer BytesWriterDrop BytesResizeCode BytesResizeFrame
  BytesResizeRow BytesResizeString.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Return.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The cursor adds a byte offset to the start of the new buffer.
     It may equal the end of the copied prefix. *)
  Lemma wps_growth_return e g f wr path size pos old Φ :
    fntbl_entry (ge_start g) (growth_start e g) -∗
    fntbl_entry (fe_bytes e) impl_PyBytes_AS_STRING -∗
    growth_locals f wr size pos -∗ growth_header wr path old -∗
    loc_in_bounds (writer_start wr path +ₗ pos) 0 -∗
    (growth_header wr path size -∗ Φ (val_of_loc (writer_start wr path +ₗ pos))) -∗
    WPs Goto "#2" {{ growth_blocks e g f, growth_post f Φ }}.
  Proof.
    iIntros "Hstart Hbytes (Ha & Hb & Hc & Hd & Hk & Hl)
      [Hfields [Hcap [Harray Hover]]] #Hend Hnext".
    iDestruct "Hfields" as "(#Hbound & Hsmall & Howner)".
    iPoseProof (resize_member (gf_writer f) wr "allocated" ltac:(by eexists)
      with "Hbound") as "#Hallocated".
    iPoseProof (forget_integer with "Hcap") as "Hcap".
    writer_jump. wps_bind.
    iApply (wp_read_integer with "Hl"). iIntros (v Hv) "Hl".
    wps_bind. iApply ("Hallocated" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hcap"). iIntros "Hcap".
    have Heq : (writer_start wr path offset{it_layout u8}ₗ pos) = writer_start wr path +ₗ pos.
    { change (writer_start wr path +ₗ (1 * pos) = writer_start wr path +ₗ pos). by rewrite Z.mul_1_l. }
    iEval (rewrite -Heq) in "Hend".
    wps_bind. wp_bind. iApply (wp_read_integer with "Hd"). iIntros (u Hu) "Hd".
    iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iPoseProof (wp__PyBytesWriter_AsString _ _ _ wr path with
      "Hstart Hbytes Harray [$Hsmall $Howner $Hbound]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Harray & Hfields)".
    iApply (wp_ptr_offset _ _ _ _ _ pos with "Hend"); [apply val_to_of_loc|done|]. iNext.
    rewrite Heq. iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". wps_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply wps_return. iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (growth_done f wr size pos with "[$Ha $Hb $Hc $Hd $Hk $Hl]").
    by iApply ("Hnext" with "[$Hfields $Hcap $Harray $Hover]").
  Qed.
End Return.
