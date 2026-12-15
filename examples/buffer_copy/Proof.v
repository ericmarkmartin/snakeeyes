From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferOrder BufferAccess
  BufferCopy CopyData.
From SnakeEyes.Iris Require Import Contract BufferCopy.
From SnakeEyes.CAPI Require Import Binary Binding Status Forward Ssize Stack BufferLayout BufferCopy.
From SnakeEyes.Examples.BufferCopy Require Import Code.
Local Open Scope string_scope.

Section Copy.
  Context `{!refinedcG Σ} {W E B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable fail : copy_error -> W -> E -> W -> Prop.
  Variable start : B -> loc.
  Variable auxiliary : loc -> buffer B -> Z -> iProp Σ.
  Local Notation api := (transfer_api runtime fail start auxiliary).
  Local Notation image := (view_image start auxiliary).

  Definition transfer_client dir :=
    match dir with Gather => impl_client_gather | Scatter => impl_client_scatter end.
  Definition params := [("target", PtrOp); ("source", PtrOp);
                        ("count", IntOp ssize_t); ("order", IntOp u8)].

  Lemma wp_transfer dir client fn :
    fntbl_entry client (transfer_client dir fn) -∗ api dir fn -∗ api dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q len code b n order xs ys w Hargs) "Hview Hflat Hw".
    iPoseProof ("Hapi" $! p q len code b n order xs ys w with "[//] Hview Hflat Hw") as "Hcall".
    destruct Hargs as (Hsize & [Hcode _] & _). unfold index_value in Hsize.
    destruct dir.
    - iApply (wp_forward params client fn [val_of_loc q;val_of_loc p;len;code] with "Hfn Hcall");
        [unfold params; check_forwarder|unfold params; check_arguments].
    - iApply (wp_forward params client fn [val_of_loc p;val_of_loc q;len;code] with "Hfn Hcall");
        [unfold params; check_forwarder|unfold params; check_arguments].
  Qed.

  Definition cycle_call (fn p q : loc) (n : val) :=
    Call (Val fn) [Val p;Val q;Val n].

  Theorem wp_roundtrip client gather scatter p q len b xs ys w :
    let n := byte_count (BufferAccess.layout b) in
    index_value len n -> suitable Scatter (BufferAccess.layout b) n c_order ->
    readonly b = false -> Z.of_nat (length xs) = n -> Z.of_nat (length ys) = n ->
    fntbl_entry client (impl_client_roundtrip scatter gather) -∗
    api Gather gather -∗ api Scatter scatter -∗ image p b c_order xs -∗
    flat_bytes q ys -∗ runtime w None -∗
    WP cycle_call client p q len {{ cycle_post runtime fail start auxiliary p q b n xs ys w }}.
  Proof.
    iIntros (n Hlen Hok Hro Hxs Hys) "Hfn #Hg #Hs Hview Hflat Hw".
    have Hcode : order_value (i2v 67 u8) c_order by done.
    iApply (wp_call (val_of_loc client) [val_of_loc p;val_of_loc q;len] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hlen)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? t ? Ha Ht]; subst.
      inversion Ht as [|c ? u ? Hc Hu]; subst.
      inversion Hu as [|d ? r ? Hd Hr]; subst. inversion Hr; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hc & Hd & _)".
      iExists (λ v, (a ↦|void*| ∗ c ↦|void*| ∗ d ↦|it_layout ssize_t| ∗
        cycle_post runtime fail start auxiliary p q b n xs ys w v)%I).
      iSplitL; last first.
      { iIntros (v) "(Ha & Hc & Hd & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hd Hlen with "Hd"). iIntros "Hd".
      iApply (wp_cast_int _ _ (i2v 67 u8) 67); [done|done|]. iNext.
      iPoseProof (full_transfer fail runtime index_value order_value image flat_bytes
        Gather (transfer_binding Gather gather) p q len (i2v 67 u8) b xs ys w
        Hlen Hcode Hok Hro Hxs Hys with "Hg Hview Hflat Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "H".
      iDestruct "H" as (out Hz mid Hfirst) "[Hw Hdata]".
      iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [[]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply (wp_int_local _ _ _ _ _ Hd Hlen with "Hd"). iIntros "Hd".
        iApply (wp_cast_int _ _ (i2v 67 u8) 67); [done|done|]. iNext.
        iDestruct "Hdata" as "[Hview Hflat]".
        iPoseProof (full_transfer fail runtime index_value order_value image flat_bytes
          Scatter (transfer_binding Scatter scatter) p q len (i2v 67 u8) b xs xs mid
          Hlen Hcode Hok Hro Hxs Hxs with "Hs Hview Hflat Hw") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (z) "H".
        iDestruct "H" as (out Hstatus after Hsecond) "[Hw Hdata]".
        iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
        iSplitL "Hd"; first by iApply (forget_int _ _ _ _ Hd Hlen with "Hd").
        iExists (Returned tt),mid,out,after. iSplit; first done.
        rewrite int_result_equiv. destruct out; by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
        iSplitL "Hd"; first by iApply (forget_int _ _ _ _ Hd Hlen with "Hd").
        iExists (Raised e),mid,(Raised e),mid. by iFrame.
  Qed.

  Corollary wp_packed client gather scatter p q len b xs ys w :
    let g := BufferAccess.layout b in let n := byte_count g in
    contiguous c_order g = true -> index_value len n -> suitable Scatter g n c_order ->
    readonly b = false -> Z.of_nat (length xs) = n -> Z.of_nat (length ys) = n ->
    fntbl_entry client (impl_client_roundtrip scatter gather) -∗
    api Gather gather -∗ api Scatter scatter -∗ image p b c_order xs -∗
    flat_bytes q ys -∗ runtime w None -∗
    WP cycle_call client p q len {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ image p b c_order xs ∗
       flat_bytes q xs ∗ runtime w None }}.
  Proof.
    iIntros (g n Hc Hlen Hok Hro Hxs Hys) "Hfn Hg Hs Hview Hflat Hw".
    iPoseProof (wp_roundtrip client gather scatter p q len b xs ys w Hlen Hok Hro Hxs Hys
      with "Hfn Hg Hs Hview Hflat Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (first mid out after [Hfirst Hnext]) "(Hres & Hview & Hbuf)".
    have Hresult : roundtrip fail g n w out after by exists first,mid.
    destruct (packed_roundtrip fail b w Hc out after Hresult) as [-> ->].
    apply direct_copy in Hfirst; [|unfold wrong_size; by rewrite Z.eqb_refl|done].
    destruct Hfirst as [-> _]. iDestruct "Hres" as "[Hval Hw]". by iFrame.
  Qed.

  Lemma wp_copy {O K T} (m : copy_model W O B K T E) receiver client fn :
    fntbl_entry client (impl_client_copy fn) -∗
    copy_api m runtime receiver fn -∗ copy_api m runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h k dst src w Hsafe) "Hd Hs Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! h k dst src w with "[//] Hd Hs Hw").
  Qed.
End Copy.
