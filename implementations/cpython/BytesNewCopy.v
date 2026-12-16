From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells UCS4Widen
  ASCIIMask BufferStorage MemCopyModel BytesNewCode BytesNewFrame BytesNewAmount.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (q : Qp) (data : option (list byte)).

  Definition bytes_argument src q n data :=
    match data with
    | None => ⌜src = NULL_loc⌝
    | Some bytes => ⌜length bytes = n⌝ ∗ src ↦{q} scan_bytes bytes
    end%I.

  Definition bytes_payload p n data :=
    match data with
    | None => byte_block (p +ₗ 32) n
    | Some bytes => (p +ₗ 32) ↦ scan_bytes bytes
    end%I.

  Definition bytes_copy_entry e data :=
    (if data is Some _ then fntbl_entry (bn_copy e) memcpy_body else emp)%I.

  Lemma bytes_source_allocated src q bytes :
    src ↦{q} scan_bytes bytes -∗ ⌜src ≠ NULL_loc⌝ ∗ loc_in_bounds src 0.
  Proof.
    iIntros "Hsrc". iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hb".
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
    iFrame "Hb". iPureIntro. intros ->. done.
  Qed.

  Lemma wps_bytes_return a b c src n p Q Φ :
    pointer_word a src -∗ integer_field b i64 n -∗ pointer_word c p -∗
    Φ (val_of_loc p) -∗
    WPs Return (UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val c))) {{ Q, bytes_new_post a b c Φ }}.
  Proof.
    iIntros "Ha Hb Hc Hpost". wps_bind.
    iPoseProof (read_cursor c p) as "#Hread". iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Hc"). iIntros "Hc". iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hb") as "Hb".
    iPoseProof (forget_word with "Hc") as "Hc". by iFrame.
  Qed.

  (* This is a length-delimited copy. The fresh terminator is
     framed so embedded NULs in the source do not end the copy. *)
  Lemma wps_bytes_copy e a b c src q n p bytes Φ :
    length bytes = n -> fntbl_entry (bn_copy e) memcpy_body -∗
    loc_in_bounds p 40 -∗ pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
    pointer_word c p -∗ src ↦{q} scan_bytes bytes -∗ byte_block (p +ₗ 32) n -∗
    (src ↦{q} scan_bytes bytes -∗ (p +ₗ 32) ↦ scan_bytes bytes -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#5" {{ bytes_new_blocks e a b c, bytes_new_post a b c Φ }}.
  Proof.
    iIntros (Hlen) "Hcopy #Hbound Ha Hb [%Hc Hc] Hsrc (%raw & %Hraw & Hdst) Hnext".
    iPoseProof (read_local_member c p struct_bytesobject "ob_sval" Hc
      ltac:(by eexists) with "Hbound") as "#Hfield".
    bytes_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hfield" with "Hc"). iIntros "Hc".
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_bytes_unsigned with "Hb"). iIntros (u Hu) "Hb".
    have Hbytes : length raw = length (scan_bytes bytes) by rewrite /scan_bytes length_fmap Hlen.
    have Hcount : val_to_Z u u64 = Some (Z.of_nat (length (scan_bytes bytes)))
      by rewrite /scan_bytes length_fmap Hlen.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hbytes Hcount with "Hcopy Hdst Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply (wps_bytes_return with "Ha Hb [$Hc] (Hnext Hsrc Hdst)").
  Qed.
End Copy.
