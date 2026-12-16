From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import Fields GCLinkFields ReserveCells IntegerCell UCS4Widen
  UTF8FillCode UTF8FillFrame UTF8FillBuffer BytesWriterDrop BytesResizeCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Writer.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma resize_member a wr name :
    is_Some (index_of (sl_members struct_bytes_writer) name) ->
    loc_in_bounds wr 552 -∗
    reads_ptr (pointer_word a wr) ((!{PtrOp} (Val a)) at{struct_bytes_writer} name)%E
      (wr at{struct_bytes_writer}ₗ name).
  Proof.
    iIntros (Hname) "#Hb !>". iIntros (Φ) "[%Ha Ha] Hnext".
    iPoseProof (read_local_member _ _ _ _ Ha Hname with "Hb") as "#Hread".
    iApply ("Hread" with "Ha"). iIntros "Ha". by iApply ("Hnext" with "[$Ha]").
  Qed.

  Lemma wps_resize_flag a wr name flag join yes no blocks Φ :
    is_Some (index_of (sl_members struct_bytes_writer) name) ->
    loc_in_bounds wr 552 -∗ pointer_word a wr -∗
    integer_field (wr at{struct_bytes_writer}ₗ name) i32 (bool_to_Z flag) -∗
    (pointer_word a wr -∗ integer_field (wr at{struct_bytes_writer}ₗ name) i32 (bool_to_Z flag) -∗
      WPs (if flag then yes else no) {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}: use{IntOp i32} ((!{PtrOp} (Val a)) at{struct_bytes_writer} name)
      then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros (Hname) "#Hb Ha Hflag Hnext". wps_bind.
    iPoseProof (resize_member a wr name Hname with "Hb") as "#Hread".
    iApply (wp_signed_cell with "Hread Ha Hflag"). iIntros (v Hv) "Ha Hflag".
    destruct flag.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hflag").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Ha Hflag").
  Qed.

  Definition resize_bytes_ptr (api a : loc) :=
    (Call (Val api) [UnOp (CastOp PtrOp) PtrOp
      (use{PtrOp} ((!{PtrOp} (Val a)) at{struct_bytes_writer} "buffer"))])%E.

  Lemma wp_resize_bytes_ptr api a wr owner Φ :
    fntbl_entry api impl_PyBytes_AS_STRING -∗ loc_in_bounds wr 552 -∗
    pointer_word a wr -∗ loc_in_bounds owner 40 -∗ pointer_word wr owner -∗
    (pointer_word a wr -∗ pointer_word wr owner -∗ Φ (val_of_loc (owner +ₗ 32))) -∗
    WP resize_bytes_ptr api a {{ Φ }}.
  Proof.
    iIntros "Hfn #Hb Ha #Hbound Hptr Hnext".
    iPoseProof (resize_member a wr "buffer" ltac:(by eexists) with "Hb") as "#Hfield".
    have Heq : wr at{struct_bytes_writer}ₗ "buffer" = wr.
    { change (wr +ₗ 0 = wr). by rewrite shift_loc_0. }
    iEval (rewrite Heq) in "Hfield".
    iPoseProof (read_word _ _ _ owner with "Hfield") as "#Hword".
    iPoseProof (read_cast with "Hword") as "#Hcast".
    rewrite /resize_bytes_ptr. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "[$Ha $Hptr]"). iIntros "[Ha Hptr]".
    iPoseProof (wp_PyBytes_AS_STRING with "Hfn Hbound") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "->".
    by iApply ("Hnext" with "Ha Hptr").
  Qed.

  (* Both routes used by Unicode encoders. The bytearray flag is
     zero, including on the path that follows the owner pointer. *)
  Theorem wp__PyBytesWriter_AsString api array bytes wr path :
    fntbl_entry api (impl__PyBytesWriter_AsString array bytes) -∗
    fntbl_entry bytes impl_PyBytes_AS_STRING -∗
    integer_field (wr +ₗ 24) i32 0 -∗ writer_fields wr path -∗
    WP call_ptr api wr {{ v, ⌜v = val_of_loc (writer_start wr path)⌝ ∗
      integer_field (wr +ₗ 24) i32 0 ∗ writer_fields wr path }}.
  Proof.
    iIntros "Hfn Hbytes Hflag (#Hb & Hsmall & Howner)".
    iApply (wp_call (val_of_loc api) [val_of_loc wr] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ v, (a ↦|void*| ∗ ⌜v = val_of_loc (writer_start wr path)⌝ ∗
        integer_field (wr +ₗ 24) i32 0 ∗ writer_fields wr path)%I).
      iSplitL; last first. { iIntros (r) "[Ha Hpost]". simpl. by iFrame. }
      writer_jump.
      iApply (wps_resize_flag a wr "use_small_buffer" (writer_small path) _ _ _ _ _ ltac:(by eexists)
        with "Hb [$Ha] Hsmall"); first done. iIntros "Ha Hsmall".
      destruct path as [|owner|owner t].
      { writer_jump. wps_bind.
        iApply (resize_member a wr "small_buffer" ltac:(by eexists) with "Hb Ha"). iIntros "Ha".
        iApply wps_return. iPoseProof (forget_word with "Ha") as "Ha".
        rewrite /writer_fields. by iFrame "∗ Hb". }
      all: writer_jump;
        iApply (wps_resize_flag a wr "use_bytearray" false _ _ _ _ _ ltac:(by eexists)
          with "Hb Ha Hflag"); iIntros "Ha Hflag";
        iDestruct "Howner" as "(Hptr & #Hbound & Htype)";
        writer_jump; wps_bind;
        iApply (wp_resize_bytes_ptr with "Hbytes Hb Ha Hbound Hptr"); iIntros "Ha Hptr";
        iApply wps_return; iPoseProof (forget_word with "Ha") as "Ha";
        rewrite /writer_fields /writer_owner; by iFrame "∗ Hb Hbound".
  Qed.
End Writer.
