From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ForkHooks.
From SnakeEyes.Iris Require Import Contract ForkHooks.
From SnakeEyes.CAPI Require Import Unary Stack Forward Binding ForkHooks.
From SnakeEyes.Examples.ForkHooks Require Import Code.

Section Clients.
  Context {W F O E : Type} `{!refinedcG Σ}.
  Variable model : fork_model W F O E.
  Variable runtime frozen : W -> iProp Σ.
  Variable waiting : fork_branch -> W -> iProp Σ.

  Lemma wp_before client api :
    fntbl_entry client (impl_client_before api) -∗
    before_api model runtime frozen api -∗ before_api model runtime frozen client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w Hmain) "Hw".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_parent client api :
    fntbl_entry client (impl_client_parent api) -∗
    after_api model runtime waiting false api -∗ after_api model runtime waiting false client.
  Proof.
    iIntros "#Hfn #Hapi !>" (branch copied Hparent) "Hw".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_child client api :
    fntbl_entry client (impl_client_child api) -∗
    after_api model runtime waiting true api -∗ after_api model runtime waiting true client.
  Proof.
    iIntros "#Hfn #Hapi !>" (branch copied Hchild) "Hw".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_legacy client api :
    fntbl_entry client (impl_client_legacy api) -∗
    after_api model runtime waiting true api -∗ after_api model runtime waiting true client.
  Proof.
    iIntros "#Hfn #Hapi !>" (branch copied Hchild) "Hw".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[//] Hw").
  Qed.

  Theorem wp_fork client child parent before duplicate w :
    main_ready model w ->
    fntbl_entry client (impl_client_fork child parent before) -∗
    before_api model runtime frozen before -∗ host_fork model frozen waiting duplicate -∗
    after_api model runtime waiting false parent -∗ after_api model runtime waiting true child -∗
    runtime w -∗ WP call_ptr client duplicate {{ fork_reply model runtime w }}.
  Proof.
    iIntros (Hmain) "Hfn Hbefore Hcopy Hparent Hchild Hw".
    iPoseProof (wp_fork_calls model runtime frozen waiting before duplicate parent child w Hmain
      with "Hbefore Hcopy Hparent Hchild Hw") as "Hcalls".
    iApply (wp_one_local_layout (it_layout i32) "duplicate" "result" with "Hfn"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". rewrite /local_blocks /frame_post.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcalls"). iIntros (u) "Hcopy".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply wp_call_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "Hcopy"). iIntros (v) "H".
    iDestruct "H" as (branch Hv) "Hafter". rewrite /fork_status in Hv.
    iApply (wps_store _ _ _ (IntOp i32) _ _ (val_to_Z_length _ _ _ Hv) with "Hm").
    iIntros (Hm) "Hm". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). rewrite branch_test.
    destruct (in_child branch); simpl.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply (wp_wand with "Hafter"). iIntros (r) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
      iFrame "Ha Hm". iExists branch. iSplit; done.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply (wp_wand with "Hafter"). iIntros (r) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
      iFrame "Ha Hm". iExists branch. iSplit; done.
  Qed.
End Clients.
