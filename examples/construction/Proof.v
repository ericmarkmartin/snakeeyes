From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction.
From SnakeEyes.CAPI Require Import Unary Ternary Reference Status Construction.
From SnakeEyes.Examples.Construction Require Import Code.

Definition creator kind :=
  match kind with ListPayload => impl_client_list_new | TuplePayload => impl_client_tuple_new end.
Definition setter kind :=
  match kind with ListPayload => impl_client_list_fill | TuplePayload => impl_client_tuple_fill end.
Definition make_one kind :=
  match kind with ListPayload => impl_client_list_one | TuplePayload => impl_client_tuple_one end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.

  Lemma wp_create kind client api :
    fntbl_entry client (creator kind api) -∗ create_spec model runtime building kind api -∗
    create_spec model runtime building kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n w Hv) "Hw".
    destruct kind; iApply (wp_forward_scalar _ _ _ _ n with "Hfn"); try done;
      iApply ("Hapi" with "[] Hw"); done.
  Qed.

  Lemma wp_fill kind client api :
    fntbl_entry client (setter kind api) -∗ fill_spec model runtime owned_ref building kind api -∗
    fill_spec model runtime owned_ref building kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i q obj slots n item w Hi) "Hb Hq Hw".
    have Hbody : setter kind api = impl_client_tuple_fill api by destruct kind; done.
    rewrite Hbody. iApply (wp_forward_three _ _ (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    iApply ("Hapi" with "[] Hb Hq Hw"); done.
  Qed.

  Lemma wp_shared client api :
    fntbl_entry client (impl_client_tuple_fill api) -∗
    shared_tuple_spec model runtime receiver owned_ref api -∗
    shared_tuple_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i q obj n item w Hi Hshared) "Hp Hq Hw".
    iApply (wp_forward_three _ _ (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    iApply ("Hapi" $! p i q obj n item w with "[] [] Hp Hq Hw"); done.
  Qed.

  Definition one_post kind q item w v : iProp Σ :=
    (live_argument receiver q (Some item) ∗
      object_post runtime owned_ref (singleton_build model kind item w) v)%I.

  Lemma wp_one kind client make set retain q item w :
    fntbl_entry client (make_one kind make set retain) -∗
    create_spec model runtime building kind make -∗
    fill_spec model runtime owned_ref building kind set -∗
    newref_spec runtime receiver owned_ref retain -∗
    publish model runtime owned_ref building -∗
    live_argument receiver q (Some item) -∗ runtime w None -∗
    WP call_ptr client q {{ one_post kind q item w }}.
  Proof.
    iIntros "Hfn #Hmake #Hset #Hretain #Hpublish Hq Hw".
    have Hbody : make_one kind make set retain = impl_client_tuple_one make set retain
      by destruct kind; done.
    rewrite Hbody.
    iApply (wp_call (val_of_loc client) [val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (slot rest ->) "[Hslot Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|arg ? tail ? Harg Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Harg _]".
      iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
      iExists (λ v, (arg ↦|void*| ∗ slot ↦|void*| ∗ one_post kind q item w v)%I).
      iSplitL "Harg Hslot Hq Hw"; last first.
      { iIntros (v) "(Harg & Hslot & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value. simpl.
      iPoseProof ("Hmake" $! (i2v 1 i64) 1 w with "[] Hw") as "Hcall";
        first by iPureIntro; apply (i2v_bool_Some true).
      iApply (wp_wand with "Hcall"). iIntros (v) "Hnew".
      iDestruct "Hnew" as (p out mid Hv) "(Htest & %Hnew & Hout)".
      have Hlen : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
      iApply wps_assign; [by right | apply val_to_of_loc |].
      iModIntro. iFrame "Hslot". iSplit; first done. iNext. iIntros "Hslot". iModIntro.
      wps_bind. iApply (wp_deref with "Hslot"); [by right | apply val_to_of_loc | exact Hslot | exact Hlen |].
      iNext. iIntros (st) "Hslot". rewrite Hcast.
      iApply (wps_if_ptr with "Htest"); first done.
      destruct out as [obj|e].
      + iDestruct "Hout" as "(%Hnz & Hb & Hw)".
        rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hslot"); [by right | apply val_to_of_loc | exact Hslot | exact Hlen |].
        iNext. iIntros (st') "Hslot". rewrite Hcast.
        iApply @wp_value. simpl. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Harg");
          [by right | apply val_to_of_loc | exact Harg | apply val_of_loc_n_length |].
        iNext. iIntros (st'') "Harg". rewrite mem_cast_id_loc.
        iApply (wp_wand with "(Hretain Hq Hw)"). iIntros (u) "(%Hu & Hq & Howned & Hw)".
        iDestruct "Hq" as "[%Hq Hreceiver]".
        destruct (val_of_to_loc _ _ Hu) as [->|[_ ->]]; last done.
        destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
        iPoseProof ("Hset" $! p (i2v 0 i64) q obj (vacant 1) 0 item mid
          with "[] Hb Howned Hw") as "Hcall"; first by iPureIntro; apply (i2v_bool_Some false).
        iApply (wp_wand with "Hcall"). iIntros (status) "H".
        iDestruct "H" as (slots result after Hfill) "[Hb Hr]".
        destruct (fill_singleton _ _ _ _ _ _ _ _ Hfill) as [-> [-> Hinstalled]].
        iDestruct "Hr" as "[_ Hw]".
        iDestruct ("Hpublish" $! kind p obj [item] after None with "Hb Hw")
          as "(%Hcontents & Href & Hw)".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_deref with "Hslot");
          [by right | apply val_to_of_loc | exact Hslot | exact Hlen |].
        iNext. iIntros (st3) "Hslot". rewrite mem_cast_id_loc. iApply wps_return.
        iSplitL "Harg". { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
        iSplitL "Hslot". { iExists (val_of_loc p). by iFrame. }
        iSplitL "Hreceiver". { by iFrame. }
        iExists (Returned obj), after. iSplit; first by iPureIntro; exists mid.
        simpl. iFrame "Hw". iExists p. by iFrame.
      + iDestruct "Hout" as "[%Heq Hw]". subst p. rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_deref with "Hslot");
          [by right | apply val_to_of_loc | exact Hslot | exact Hlen |].
        iNext. iIntros (st') "Hslot". rewrite Hcast. iApply wps_return.
        iSplitL "Harg". { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
        iSplitL "Hslot". { iExists v. by iFrame. }
        iFrame "Hq". iExists (Raised e), mid. iSplit; first by iPureIntro; exists mid.
        by iFrame.
  Qed.
End Clients.
