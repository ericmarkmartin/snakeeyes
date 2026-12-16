From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen
  UTF8FillCode UTF8FillBuffer UTF8FillStart BytesWriterDrop BytesResizeCode BytesResizeString.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Size.
  Context `{!refinedcG Σ}.

  (* The prefix may cover the whole allocation. The integer result
     comes from subtracting the live pointers to the same array. *)
  Theorem wp__PyBytesWriter_GetSize api start array bytes wr path data :
    Z.of_nat (length data) < max_int i64 ->
    fntbl_entry api (impl__PyBytesWriter_GetSize start) -∗
    fntbl_entry start (impl__PyBytesWriter_AsString array bytes) -∗
    fntbl_entry bytes impl_PyBytes_AS_STRING -∗
    integer_field (wr +ₗ 24) i32 0 -∗ writer_payload wr path data -∗
    WP call_pair api wr (writer_end wr path data)
    {{ v, ⌜val_to_Z v i64 = Some (Z.of_nat (length data))⌝ ∗
      integer_field (wr +ₗ 24) i32 0 ∗ writer_payload wr path data }}.
  Proof.
    iIntros (Hsize) "Hfn Hstart Hbytes Hflag [Hfields Hdata]".
    iApply (wp_call (val_of_loc api)
      [val_of_loc wr; val_of_loc (writer_end wr path data)] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|c [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hc _]".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗
        ⌜val_to_Z v i64 = Some (Z.of_nat (length data))⌝ ∗
        integer_field (wr +ₗ 24) i32 0 ∗ writer_payload wr path data)%I).
      iSplitL; last first. { iIntros (r) "(Ha & Hb & Hc & Hpost)". simpl. by iFrame. }
      writer_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp__PyBytesWriter_AsString with "Hstart Hbytes Hflag Hfields") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hflag & Hfields)".
      iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
      iIntros (Hc) "Hc". wps_bind.
      iApply (wp_writer_length _ _ _ _ _ _ Hsize with "[$Hb] [$Hc] [$Hfields $Hdata]");
        [done|done|].
      iIntros (u Hu) "Hb Hc Hdata". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_word with "Hb") as "Hb".
      iPoseProof (forget_word with "Hc") as "Hc". by iFrame.
  Qed.
End Size.
