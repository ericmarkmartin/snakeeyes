From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import IndexedFrame IntegerCell ReserveCells BytesWriterCode
  BytesWriterRow BytesWriterFrame BytesWriterPrepare.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.

  (* Start in small-buffer mode, restoring the rest of the writer
     to the continuation before _Prepare can resize it. *)
  Theorem wp__PyBytesWriter_Alloc api prepare e wr v n (Φ : val -> iProp Σ) :
    val_to_Z v i64 = Some n -> 0 ≤ n ->
    fntbl_entry api (impl__PyBytesWriter_Alloc prepare) -∗
    fntbl_entry prepare (prepare_body e) -∗ writer_initial wr -∗
    (writer_fixed wr -∗ integer_field (wr +ₗ 32) i32 1 -∗ writer_area wr -∗
      prepare_effect e wr (small_start wr) 512 0 n Φ) -∗
    WP call_index api wr v {{ Φ }}.
  Proof.
    iIntros (Hv Hn) "Hfn Hprepare ((Hfixed & [Hcap Hmin] & Hflag) & Harea) Hnext".
    iDestruct "Hfixed" as "(%Halign & #Hbound & Hptr & Hmisc)".
    iAssert (writer_fixed wr) with "[Hptr Hmisc]" as "Hfixed".
    { rewrite /writer_fixed. by iFrame "∗ Hbound". }
    iApply (wp_indexed_frame (impl__PyBytesWriter_Alloc prepare) "writer" "size" _ _ _ _ _ ltac:(done) ltac:(done) Hv with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    iPoseProof (read_local_member a wr struct_bytes_writer "use_small_buffer" Ha
      ltac:(by eexists) with "Hbound") as "#Hsmall".
    iPoseProof (read_local_member a wr struct_bytes_writer "allocated" Ha
      ltac:(by eexists) with "Hbound") as "#Hallocated".
    iPoseProof (read_local_member a wr struct_bytes_writer "small_buffer" Ha
      ltac:(by eexists) with "Hbound") as "#Hbuffer".
    iPoseProof (forget_integer with "Hflag") as "Hflag".
    iPoseProof (forget_integer with "Hcap") as "Hcap".
    indexed_jump. rewrite /AddrOf. wps_bind. iApply ("Hsmall" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ 1 with "Hflag"); first done. iIntros "Hflag".
    wps_bind. iApply (wp_cast_int _ _ (i2v 512 i64) 512); [done|done|]. iNext.
    wps_bind. iApply ("Hallocated" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ 512 with "Hcap"); first done. iIntros "Hcap".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply ("Hbuffer" with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iPoseProof (wp__PyBytesWriter_Prepare prepare e wr (small_start wr) v n 512 0 Φ
      Hv Hn ltac:(lia) with "Hprepare Hbound [$Hcap $Hmin] (Hnext Hfixed Hflag Harea)") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v') "Hpost". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
    rewrite /indexed_post /indexed_locals /=. by iFrame.
  Qed.

  Theorem wp_writer_small api prepare e wr v n :
    val_to_Z v i64 = Some n -> 0 ≤ n ≤ 512 ->
    fntbl_entry api (impl__PyBytesWriter_Alloc prepare) -∗
    fntbl_entry prepare (prepare_body e) -∗ writer_initial wr -∗
    WP call_index api wr v {{ r,
      ⌜r = val_of_loc (small_start wr)⌝ ∗ writer_reserved wr n ∗ writer_area wr }}.
  Proof.
    iIntros (Hv Hn) "Hfn Hprepare Hinit".
    iApply (wp__PyBytesWriter_Alloc _ _ _ _ _ _ _ Hv (proj1 Hn) with "Hfn Hprepare Hinit").
    iIntros "Hfixed Hflag Harea". rewrite /prepare_effect Z.add_0_l.
    have Hmax : max_int i64 = 9223372036854775807 by done.
    rewrite Hmax !bool_decide_false; try lia.
    iIntros "Hcap". rewrite /writer_reserved /writer_header. by iFrame.
  Qed.
End Allocate.
