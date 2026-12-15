From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadLocal.
From SnakeEyes.Iris Require Import Contract ThreadLocal.
From SnakeEyes.CAPI Require Import Unary Nullary Binary Stack Forward Binding ThreadLocal.
From SnakeEyes.Examples.ThreadLocal Require Import Code.

Section Clients.
  Context {K : Type} `{Countable Native, !refinedcG Σ}.
  Variable address : K -> loc.
  Variable key : K -> Qp -> key_phase -> iProp Σ.
  Variable freed : K -> iProp Σ.
  Variable running : worker_id Native -> iProp Σ.
  Variable cell : K -> nat -> worker_id Native -> loc -> iProp Σ.
  Variable worker : worker_id Native.

  Lemma wp_alloc client api :
    fntbl_entry client (impl_client_alloc api) -∗
    tss_alloc_api address key api -∗ tss_alloc_api address key client.
  Proof.
    iIntros "#Hfn #Hapi !>". iApply (wp_forward_nullary with "Hfn"). done.
  Qed.

  Lemma wp_free client api :
    fntbl_entry client (impl_client_free api) -∗
    tss_free_api address key freed api -∗ tss_free_api address key freed client.
  Proof.
    iIntros "#Hfn #Hapi !>" (out st) "H".
    iApply (wp_forward_void [("receiver", PtrOp)] client api
      [val_of_loc (default NULL_loc (address <$> out))] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! out st with "H").
  Qed.

  Lemma wp_created client api :
    fntbl_entry client (impl_client_is_created api) -∗
    tss_created_api address key api -∗ tss_created_api address key client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k q st) "H".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "H").
  Qed.

  Lemma wp_create client api :
    fntbl_entry client (impl_client_create api) -∗
    tss_create_api address key cell api -∗ tss_create_api address key cell client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k st workers) "H".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! k st workers with "H").
  Qed.

  Lemma wp_delete client api :
    fntbl_entry client (impl_client_delete api) -∗
    tss_delete_api address key api -∗ tss_delete_api address key client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k st) "H".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc (address k)] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "H").
  Qed.

  Lemma wp_set client api :
    fntbl_entry client (impl_client_set api) -∗
    tss_set_api address key running cell worker api -∗
    tss_set_api address key running cell worker client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k q n old a) "H".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" $! k q n old a with "H").
  Qed.

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    tss_get_api address key running cell worker api -∗
    tss_get_api address key running cell worker client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k q n a) "H".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "H").
  Qed.

  Theorem wp_refresh client create del k st workers :
    fntbl_entry client (impl_client_refresh create del) -∗
    tss_delete_api address key del -∗ tss_create_api address key cell create -∗ key k 1 st -∗
    WP call_ptr client (address k) {{ creation_post key cell NULL_loc local_status k
      (after_delete st) workers }}.
  Proof.
    iIntros "Hfn Hdelete Hcreate Hk".
    iPoseProof (wp_refresh_calls address key cell del create k st workers
      with "Hdelete Hcreate Hk") as "Hcalls".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (u) "Hcreate".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcreate"). iIntros (v) "Hpost". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Theorem wp_put client get set k q n old a :
    fntbl_entry client (impl_client_put get set) -∗
    tss_set_api address key running cell worker set -∗
    tss_get_api address key running cell worker get -∗ access key running cell k q n worker old -∗
    WP call_pair client (address k) a {{ put_post key running cell worker k q n old a }}.
  Proof.
    iIntros "Hfn Hset Hget H".
    iPoseProof (wp_put_calls address key running cell worker set get k q n old a
      with "Hset Hget H") as "Hcalls".
    iApply (wp_call (val_of_loc client) [val_of_loc (address k); val_of_loc a] with "Hfn").
    - apply val_to_of_loc.
    - repeat (constructor; [apply val_of_loc_n_length|]). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|p ? rest ? Hp Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "(Hp & Hb & _)".
      iExists (local_post p b (put_post key running cell worker k q n old a)).
      iSplitL "Hp Hb Hcalls"; last (iIntros (v) "(Hp & Hb & H)"; by iFrame).
      rewrite /local_post. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply (wp_wand with "Hcalls"). iIntros (v) "H".
      iDestruct "H" as (ok Hv) "H". rewrite /local_status in Hv.
      iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct ok; simpl.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        wps_bind. iApply (wp_call_pointer _ _ _ _ Hp with "Hp"). iIntros "Hp".
        iApply (wp_wand with "H"). iIntros (z) "H". iApply wps_return.
        iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp". iFrame "Hp Hb".
        by iExists true.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
        iApply wps_return. iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
        iFrame "Hp Hb". iExists false. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Clients.
