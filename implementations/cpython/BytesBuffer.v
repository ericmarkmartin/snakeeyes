From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields Payload BytesBufferCode.
Local Open Scope string_scope.

Lemma bytes_layout :
  ly_size struct_bytesobject = 40%nat /\
  offset_of (sl_members struct_bytesobject) "ob_base" = Some 0%nat /\
  offset_of (sl_members struct_bytesobject) "ob_sval" = Some 32%nat /\
  impl_Py_SIZE = ContainerCode.impl_Py_SIZE.
Proof. done. Qed.

Section Bytes.
  Context `{!refinedcG Σ}.

  Lemma read_bytes_start a h :
    has_layout_loc a void* ->
    loc_in_bounds h 33 -∗
    reads_ptr (a ↦ val_of_loc h)
      (UnOp (CastOp PtrOp) PtrOp (&((!{PtrOp} (Val a)) at{struct_bytesobject} "ob_sval")))%E
      (h +ₗ 32).
  Proof.
    iIntros (Ha) "#Hbounds". iApply read_cast. iIntros "!>" (Φ) "Ha HΦ".
    rewrite /AddrOf. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    (* CPython allocates 33+n, which may be less than the 40-byte
       padded declaration. Address formation needs just the prefix. *)
    rewrite /GetMember.
    iApply (wp_ptr_offset _ _ h _ _ 32); [apply val_to_of_loc|done| |].
    - rewrite offset_loc_sz1; last done.
      iApply (loc_in_bounds_offset with "Hbounds"); first done.
      all: destruct h; simpl; lia.
    - iNext. rewrite offset_loc_sz1; last done. by iApply "HΦ".
  Qed.

  (* The only access to the character array is its address. No byte
     contents or data permissions are needed to construct the view. *)
  Theorem wp_bytes_buffer_getbuffer api fill size h p v flags n (Φ : val -> iProp Σ) :
    int_value v flags ->
    fntbl_entry api (impl_bytes_buffer_getbuffer fill size) -∗
    fntbl_entry size impl_Py_SIZE -∗
    loc_in_bounds h 33 -∗ var_size h n -∗
    (∀ len, ⌜val_to_Z len ssize_t = Some n⌝ -∗ var_size h n -∗
       WP fill_info_call fill (p,h,h +ₗ 32,len,i2v 1 i32,v) {{ Φ }}) -∗
    WP get_call api (h,p,v) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi #Hsize #Hbounds Hn Hfill".
    iApply (wp_call (val_of_loc api) [val_of_loc h;val_of_loc p;v] with "Hapi").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst. inversion H3; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ r, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|it_layout i32| ∗ Φ r)%I).
      iSplitL; last first.
      { iIntros (r) "(Ha & Hb & Hc & Hr)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (read_local _ h Ha) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply (read_bytes_start _ _ Ha with "Hbounds Ha"). iIntros "Ha".
      iPoseProof (read_Py_SIZE _ h n with "Hsize") as "#Hread".
      iPoseProof (read_size_call a h _ _ _ Ha with "Hread") as "#Hlen".
      iApply ("Hlen" with "[$Ha $Hn]"). iIntros (len Hlen) "[Ha Hn]".
      iApply @wp_value. iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
      iApply (wp_wand with "(Hfill [//] Hn)"). iIntros (r) "Hr". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hc Hv with "Hc") as "Hc". by iFrame.
  Qed.
End Bytes.
