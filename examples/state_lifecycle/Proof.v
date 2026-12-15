From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle.
From SnakeEyes.Iris Require Import Contract StateLifecycle.
From SnakeEyes.CAPI Require Import Binding Unary Nullary Stack Forward ThreadAPI StateLifecycle.
From SnakeEyes.Examples.StateLifecycle Require Import Code.

Section Clients.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable runtime : W -> iProp Σ.
  Variable saved reset : T -> I -> iProp Σ.
  Variable retired : T -> iProp Σ.
  Variable authority : I -> interpreter_phase -> iProp Σ.
  Variable handles : state_handles T I.

  Lemma wp_new_thread client api :
    fntbl_entry client (impl_client_new_thread api) -∗
    new_thread_api model worker ops runtime saved handles api -∗
    new_thread_api model worker ops runtime saved handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current i w Hactive) "Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! current i w with "[//] Hw").
  Qed.

  Lemma wp_new_interpreter client api :
    fntbl_entry client (impl_client_new_interpreter api) -∗
    new_interpreter_api model worker ops runtime authority handles api -∗
    new_interpreter_api model worker ops runtime authority handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current i w Hcan) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" $! current i w with "[//] Hw").
  Qed.

  Lemma wp_clear_thread client api :
    fntbl_entry client (impl_client_clear_thread api) -∗
    clear_thread_api model worker ops runtime saved reset handles api -∗
    clear_thread_api model worker ops runtime saved reset handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current i target w Hv) "Ht Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api
      [val_of_loc (thread_address handles target)] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! current i target w with "[//] Ht Hw").
  Qed.

  Lemma wp_delete_thread client api :
    fntbl_entry client (impl_client_delete_thread api) -∗
    delete_thread_api model worker ops runtime reset retired handles api -∗
    delete_thread_api model worker ops runtime reset retired handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current i target w Hv) "Ht Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api
      [val_of_loc (thread_address handles target)] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! current i target w with "[//] Ht Hw").
  Qed.

  Lemma wp_clear_interpreter client api :
    fntbl_entry client (impl_client_clear_interpreter api) -∗
    clear_interpreter_api model worker ops runtime authority handles api -∗
    clear_interpreter_api model worker ops runtime authority handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current i target w Hv) "Ht Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api
      [val_of_loc (interpreter_address handles target)] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! current i target w with "[//] Ht Hw").
  Qed.

  Lemma wp_delete_interpreter client api :
    fntbl_entry client (impl_client_delete_interpreter api) -∗
    delete_interpreter_api model worker ops runtime authority handles api -∗
    delete_interpreter_api model worker ops runtime authority handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current i target w Hv) "Ht Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api
      [val_of_loc (interpreter_address handles target)] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! current i target w with "[//] Ht Hw").
  Qed.

  Theorem wp_temporary client clear delete create current i w :
    active model worker ops current i w ->
    fntbl_entry client (impl_client_temporary clear delete create) -∗
    new_thread_api model worker ops runtime saved handles create -∗
    clear_thread_api model worker ops runtime saved reset handles clear -∗
    delete_thread_api model worker ops runtime reset retired handles delete -∗ runtime w -∗
    WP call_ptr client (interpreter_address handles i) {{
      temporary_status model worker ops runtime retired current i w }}.
  Proof.
    iIntros (Hactive) "Hfn Hcreate Hclear Hdelete Hw".
    iPoseProof (wp_temporary_calls model worker ops runtime saved reset retired handles
      create clear delete current i w Hactive with "Hcreate Hclear Hdelete Hw") as "Hcalls".
    iApply (wp_one_local "receiver" "temp" with "Hfn"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". rewrite /local_blocks /local_post.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (v) "H".
    iDestruct "H" as (out) "[[%Hv Htest] H]".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hm"). iIntros (Hm) "Hm".
    wps_bind. iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
    iNext. iIntros (st) "Hm". rewrite Hcast.
    iApply (wps_if_ptr with "Htest"); first done. destruct out as [t|]; simpl in *.
    - have Hnz := thread_nonzero handles t.
      rewrite bool_decide_true; last by intros Hnull; rewrite Hnull in Hnz.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last by rewrite Hnull in Hnz.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_wand with "H"). iIntros (u) "Hdelete".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_wand with "Hdelete"). iIntros (r) "Hpost".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      iFrame "Ha Hm". iExists true. iFrame. iPureIntro. apply (i2v_bool_Some true).
    - rewrite bool_decide_false; last by intros Hnull; apply Hnull.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      iApply wps_return. iFrame "Ha". iSplitL "Hm"; first (iExists v; by iFrame).
      iExists false. iFrame. iPureIntro. apply (i2v_bool_Some false).
  Qed.
End Clients.
