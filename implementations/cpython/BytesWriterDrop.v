From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells ReferenceWrappers UTF8FillFrame
  UTF8FillResult BytesWriterCode BytesWriterRow.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Ltac writer_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Local Ltac writer_done Ha Hb Hc Hv :=
  writer_jump; iApply (wps_if _ _ _ _ _ _ _ 0); [done|];
  writer_jump; iApply wps_return;
  iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha";
  iPoseProof (forget_reference _ _ _ Hb Hv with "Hb") as "Hb";
  iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc"; by iFrame.

Section Drop.
  Context `{!refinedcG Σ}.

  (* Py_CLEAR clears the field before calling Py_DECREF. A callback
     may mutate the object again. The null path keeps the old bytes,
     which can be the integer zeros written by memset. *)
  Definition writer_release dec wr raw p (R : iProp Σ) :=
    (if bool_decide (p ≠ NULL_loc)
     then wr ↦ val_of_loc NULL_loc -∗ WP call_ptr dec p {{ _, R }}
     else wr ↦ raw -∗ R)%I.

  Theorem wp__PyBytesWriter_Dealloc api dec wr raw p R :
    has_layout_loc wr void* -> val_to_loc raw = Some p ->
    fntbl_entry api (impl__PyBytesWriter_Dealloc dec) -∗ loc_in_bounds wr 552 -∗
    wp_if_precond p -∗ wr ↦ raw -∗ writer_release dec wr raw p R -∗
    WP call_ptr api wr {{ _, R }}.
  Proof.
    iIntros (Hw Hv) "Hfn #Hbound Htest Hptr Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc wr] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      iExists (λ _, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ R)%I).
      iSplitL; last first. { iIntros (r) "(Ha & Hb & Hc & HR)". simpl. by iFrame. }
      writer_jump. writer_jump.
      iPoseProof (read_local_member a wr struct_bytes_writer "buffer" Ha
        ltac:(by eexists) with "Hbound") as "#Hfield".
      have Heq := proj1 (writer_layout wr). unfold writer_field in Heq. rewrite Heq.
      wps_bind. iApply ("Hfield" with "Ha"). iIntros "Ha".
      iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
      iIntros (Hc) "Hc". wps_bind. wp_bind.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_reference_load _ _ _ _ Hw Hv with "Hptr"). iIntros "Hptr".
      iApply (wps_store _ _ _ PtrOp with "Hb"); first exact (val_to_loc_length raw (ex_intro _ _ Hv)).
      iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wp_reference_test _ _ _ Hv with "Htest").
      iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (p ≠ NULL_loc)))); first by apply i2v_bool_Some.
      rewrite /writer_release. case_bool_decide as Hp; writer_jump.
      + destruct (val_of_to_loc _ _ Hv) as [-> | [_ Hnull]]; last contradiction.
        iPoseProof (forget_reference _ _ _ Hw Hv with "Hptr") as "Hptr".
        wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply (wps_store _ _ _ PtrOp with "Hptr"); first apply val_of_loc_n_length.
        iIntros (_) "Hptr". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply wp_operand. iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
        iApply (wp_cast_loc _ _ _ _ Hv). iNext.
        iApply (wp_wand with "(Hnext Hptr)"). iIntros (v) "HR".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        writer_done Ha Hb Hc Hv.
      + iSpecialize ("Hnext" with "Hptr"). writer_done Ha Hb Hc Hv.
  Qed.
End Drop.
