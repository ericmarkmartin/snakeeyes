From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text AsciiConversion.
From SnakeEyes.Iris Require Import Contract AsciiConversion.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward AsciiConversion.
From SnakeEyes.Examples.AsciiConversion Require Import Code.

Definition parser_client which :=
  match which with SignedLong => impl_client_signed | UnsignedLong => impl_client_unsigned end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {E : Type}.
  Variable errno : E -> iProp Σ.
  Variable erange : E.

  Lemma wp_compare client api :
    fntbl_entry client (impl_client_compare api) -∗ compare_api api -∗ compare_api client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q s t) "Hp Hq".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq").
  Qed.

  Lemma wp_bounded client api :
    fntbl_entry client (impl_client_bounded api) -∗ bounded_api api -∗ bounded_api client.
  Proof.
    iIntros "#Hfn #Hapi !>" (size n [Hsize Hn]). iIntros "!>" (p q s t) "Hp Hq".
    iPoseProof ("Hapi" $! size n with "[]") as "#Hentry"; first done.
    iPoseProof ("Hentry" $! p q s t with "Hp Hq") as "Hcall".
    iApply (wp_forward [("left", PtrOp); ("right", PtrOp); ("size", IntOp ssize_t)]
      client api [val_of_loc p.1; val_of_loc q.1; size] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_parse which client api :
    fntbl_entry client (parser_client which api) -∗
    parse_api errno erange which api -∗ parse_api errno erange which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p endpoint v s base before [Hv Hbase]) "Hp Hend Herr".
    have Hbody : parser_client which api = impl_client_signed api by destruct which; done.
    rewrite Hbody. unfold radix in Hv.
    iPoseProof ("Hapi" $! p endpoint v s base before with "[] Hp Hend Herr") as "Hcall";
      first done.
    iApply (wp_forward [("input", PtrOp); ("end", PtrOp); ("base", IntOp i32)] client api
      [val_of_loc p.1; val_of_loc (default NULL_loc endpoint); v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  (* The returned pointer aliases the input string. It can be dereferenced
     even after overflow or when the scan reaches the terminating NUL. *)
  Lemma wp_delimiter client api p s before :
    let result := parse long_half SignedLong 10 s in
    fntbl_entry client (impl_client_delimiter api) -∗
    parse_api errno erange SignedLong api -∗ name p s -∗ errno before -∗
    WP call_ptr client p.1 {{ v,
      ⌜val_to_Z v u8 = Some (delimiter s (consumed result))⌝ ∗
      name p s ∗ errno (error_after erange before result) }}.
  Proof.
    intros result. iIntros "Hfn Hapi Hp Herr".
    iApply (wp_one_local "receiver" "end" with "Hfn"); try done.
    iIntros (a m Ha) "Ha Hm".
    iApply wps_goto. { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /LValue /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value. iApply @wp_value.
    iPoseProof (run_parse long_half name slot written radix errno erange SignedLong
      (entry SignedLong api) p m (i2v 10 i32) s 10 before
      with "Hapi Hp Hm Herr") as "Hcall"; [done|unfold valid_base; lia|].
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (n Hv [Hn Hpos]) "(Hp & [%Hm Hm] & Herr)".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. wp_bind.
    iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|apply val_of_loc_n_length|].
    iNext. iIntros (st') "Hm". rewrite mem_cast_id_loc. wp_bind.
    iApply (wp_cast_loc _ _ (p.1 +ₗ consumed result)); first apply val_to_of_loc. iNext.
    iDestruct (name_byte _ _ _ Hpos with "Hp") as (b Hb) "[Hb Hback]".
    iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
    iNext. iIntros (st'') "Hb".
    have Hbyte : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
    rewrite (mem_cast_id_int _ _ _ Hbyte). iApply wps_return.
    iSplitL "Ha". { iApply (forget_pointer _ _ Ha with "Ha"). }
    iSplitL "Hm". { iApply (forget_pointer _ _ Hm with "Hm"). }
    iFrame "Herr". iSplit; first by rewrite Hbyte Hb. iApply ("Hback" with "Hb").
  Qed.
End Clients.
