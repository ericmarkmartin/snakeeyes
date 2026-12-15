From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory LocaleStrings.
From SnakeEyes.Iris Require Import Contract LocaleStrings.
From SnakeEyes.CAPI Require Import Unary Binary Stack CString Memory LocaleStrings.
From SnakeEyes.Examples.LocaleStrings Require Import Code.

Definition convert_client op :=
  match op with ToWide => impl_client_decode | ToBytes => impl_client_encode end.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable configured : configuration -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wp_convert op client api :
    fntbl_entry client (convert_client op api) -∗
    locale_api configured token op api -∗ locale_api configured token op client.
  Proof.
    iIntros "#Hfn #Hapi !>" (config p output data Hdata) "Hready Hp Hslot".
    have Hbody : convert_client op api = impl_client_decode api by destruct op; done.
    rewrite Hbody. iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! config p output data with "[//] Hready Hp Hslot").
  Qed.

  (* Success recovers the original bytes as a separately owned PyMem
     allocation. The temporary raw allocation is released on both paths
     leaving the second conversion. *)
  Lemma wp_roundtrip client raw decoder encoder p data :
    input_ok ToWide data ->
    fntbl_entry client (impl_client_roundtrip raw decoder encoder) -∗
    locale_api configured token ToWide decoder -∗ locale_api configured token ToBytes encoder -∗
    free_api token RawDomain raw -∗ configured Utf8Mode -∗ cstring p data -∗
    WP call_ptr client p {{ roundtrip_post configured token p data }}.
  Proof.
    iIntros (Hinput) "Hfn Hdecode Hencode Hraw Hready Hp".
    iPoseProof (wp_start configured token decoder encoder raw p data Hinput with
      "Hdecode Hencode Hraw Hready Hp") as "Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (o rest ->) "[Ho Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (m tail ->) "[Hm Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1; subst.
      simpl. iDestruct "Hargs" as "[Ha _]".
      iExists (λ z, (a ↦|void*| ∗ o ↦|void*| ∗ m ↦|void*| ∗
        roundtrip_post configured token p data z)%I).
      iSplitL "Ha Ho Hm Hstart"; last first.
      { iIntros (z) "(Ha & Ho & Hm & Hz)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wp_wand with "Hstart"). iIntros (v) "[Hp H]".
      iDestruct "H" as (wide Hv) "[Htest H]".
      have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hm").
      iIntros (Hm) "Hm". wps_bind.
      iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
      iNext. iIntros (st1) "Hm". rewrite Hcast.
      iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hready]|[%Hnz Hcall]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Ha Ho Hready Hp".
        iSplitL "Hm". { iExists v. by iFrame. }
        iExists NULL_loc. iSplit; first by iPureIntro; apply val_to_of_loc. by iLeft.
      + rewrite bool_decide_true; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
        iNext. iIntros (st2) "Hm". rewrite Hcast. iApply @wp_value.
        destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
        iApply (wp_wand with "Hcall"). iIntros (z) "H". iDestruct "H" as (r Hz) "Hdrop".
        have Hlen : has_layout_val z void* by apply val_to_loc_length; eauto.
        have Hzcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
        iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Ho"). iIntros (Ho) "Ho".
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
        iNext. iIntros (st3) "Hm". rewrite mem_cast_id_loc.
        iApply (wp_wand with "Hdrop"). iIntros (ignored) "[Hready Hout]".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_deref with "Ho"); [by right|apply val_to_of_loc|exact Ho|exact Hlen|].
        iNext. iIntros (st4) "Ho". rewrite Hzcast. iApply wps_return.
        iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm".
        iFrame "Ha Hm Hready Hp". iSplitL "Ho". { iExists z. by iFrame. }
        iExists r. by iFrame.
  Qed.

  Lemma wp_discard client free copy raw decoder encoder p data :
    input_ok ToWide data ->
    fntbl_entry client (impl_client_discard free copy) -∗
    fntbl_entry copy (impl_client_roundtrip raw decoder encoder) -∗
    locale_api configured token ToWide decoder -∗ locale_api configured token ToBytes encoder -∗
    free_api token RawDomain raw -∗ free_api token MemDomain free -∗
    configured Utf8Mode -∗ cstring p data -∗
    WP call_ptr client p {{ _, configured Utf8Mode ∗ cstring p data }}.
  Proof.
    iIntros (Hinput) "Hfn Hcopy Hdecode Hencode Hraw Hfree Hready Hp".
    iPoseProof (wp_roundtrip copy raw decoder encoder p data Hinput with
      "Hcopy Hdecode Hencode Hraw Hready Hp") as "Hcall".
    iApply (wp_one_local "receiver" "out" with "Hfn"); try done.
    iIntros (a m Ha) "Ha Hm".
    iApply wps_goto. { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hready & Hp & H)".
    iDestruct "H" as (q Hv) "Hout".
    iDestruct (free_copy with "Hfree Hout") as "[Htest H]".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hm"). iIntros (Hm) "Hm".
    wps_bind. iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
    iNext. iIntros (st1) "Hm". rewrite Hcast.
    iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[->|[%Hnz Hdrop]]".
    - rewrite bool_decide_false; last by intros H; apply H.
      iApply wps_goto. { rewrite /local_blocks lookup_fmap. reflexivity. }
      iNext. iApply wps_return. iFrame "Ha Hready Hp". iExists v. by iFrame.
    - rewrite bool_decide_true; last done.
      iApply wps_goto. { rewrite /local_blocks lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
      iNext. iIntros (st2) "Hm". rewrite Hcast.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply (wp_wand with "Hdrop"). iIntros (ignored) "_".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm". by iFrame.
  Qed.
End Clients.
