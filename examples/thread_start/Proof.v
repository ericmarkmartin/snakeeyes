From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadStart.
From SnakeEyes.Iris Require Import Contract ThreadStart.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward Binding Status Branch ThreadLocks ThreadStart.
From SnakeEyes.Examples.ThreadStart Require Import Code.

Section Clients.
  Context {Native : Type} `{!refinedcG Σ}.
  Variable profile : id_profile.
  Variable ident : worker_id Native -> Z.
  Variable ready : iProp Σ.
  Variable detached finished safe : worker_id Native -> iProp Σ.
  Variable issued : worker_id Native -> loc -> loc -> iProp Σ.
  Variable share held : loc -> Qp -> iProp Σ.
  Variable protected : iProp Σ.

  Lemma wp_start client api :
    fntbl_entry client (impl_client_start api) -∗
    start_api profile ident ready detached finished issued api -∗
    start_api profile ident ready detached finished issued client.
  Proof.
    iIntros "#Hfn #Hapi !>" (f a P) "Hready Hcb HP".
    iApply (wp_forward [("worker", PtrOp); ("payload", PtrOp)] client api
      [val_of_loc f; val_of_loc a] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! f a P with "Hready Hcb HP").
  Qed.

  Lemma wp_exit client api :
    fntbl_entry client (impl_client_exit api) -∗
    exit_api detached safe api -∗ exit_api detached safe client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hsafe Hdetached".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hsafe Hdetached").
  Qed.

  Lemma wp_notify client release :
    fntbl_entry client (impl_client_notify release) -∗
    release_api share held protected release -∗ release_api share held protected client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h q) "Hheld HP".
    iApply (wp_forward_void [("receiver", PtrOp)] client release [val_of_loc h] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "Hheld HP").
  Qed.

  (* A failed launch leaves the caller responsible for release. A
     successful launch passes both the release token and the protected
     resource to the detached client_notify callback. *)
  Theorem wp_transfer client api notify release h q :
    fntbl_entry client (impl_client_transfer api notify) -∗
    fntbl_entry notify (impl_client_notify release) -∗
    start_api profile ident ready detached (released detached share h q) issued api -∗
    release_api share held protected release -∗ ready -∗ held h q -∗ protected -∗
    WP call_ptr client h {{ transfer_post profile ident ready issued held protected notify h q }}.
  Proof.
    iIntros "Hfn Hnotify Hstart Hrelease Hready Hheld HP".
    iPoseProof (wp_notify with "Hnotify Hrelease") as "Hcb".
    iPoseProof (transfer_calls profile ident ready detached issued share held protected api notify h q
      with "Hstart Hcb Hready Hheld HP") as "Hcalls".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (v) "Hpost". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  (* Releasing synchronously on the sentinel is sound only when a
     successful ID cannot equal that sentinel. *)
  Theorem wp_transfer_or_release client transfer api notify release h q :
    profile = ReservedFailure ->
    fntbl_entry client (impl_client_transfer_or_release release transfer) -∗
    fntbl_entry transfer (impl_client_transfer api notify) -∗
    fntbl_entry notify (impl_client_notify release) -∗
    start_api profile ident ready detached (released detached share h q) issued api -∗
    release_api share held protected release -∗ ready -∗ held h q -∗ protected -∗
    WP call_ptr client h {{ v, ready ∗ ∃ scheduled,
      ⌜val_to_Z v i32 = Some (bool_code scheduled)⌝ ∗
      if scheduled then ∃ w, issued w notify h else share h q }}.
  Proof.
    iIntros (Hpolicy) "Hfn Htransfer Hnotify Hstart #Hrelease Hready Hheld HP".
    iPoseProof (wp_transfer transfer api notify release h q
      with "Htransfer Hnotify Hstart Hrelease Hready Hheld HP") as "Hcalls".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (v) "[Hready H]".
    iDestruct "H" as (out Hcan Hret) "H".
    have Hmax : val_to_Z (i2v (max_int u64) u64) u64 = Some invalid_thread_id
      by vm_compute; reflexivity.
    iApply (wp_int_eq _ _ _ _ invalid_thread_id); [exact Hret|exact Hmax|].
    iNext. iApply wps_if; first apply i2v_bool_Some.
    rewrite Hpolicy in Hcan. destruct out as [w|].
    - have Hne := proj2 Hcan eq_refl. rewrite /reported_id (bool_decide_false _ Hne). simpl.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha Hready". iExists true. iSplit; first (iPureIntro; apply (i2v_bool_Some true)).
      by iExists w.
    - simpl. iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iDestruct "H" as "[Hheld HP]".
      iPoseProof ("Hrelease" $! h q with "Hheld HP") as "H".
      iApply (wp_wand with "H"). iIntros (u) "Hq".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha Hready".
      iExists false. iFrame. iPureIntro. apply (i2v_bool_Some false).
  Qed.
End Clients.
