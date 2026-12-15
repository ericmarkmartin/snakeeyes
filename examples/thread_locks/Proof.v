From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadLocks.
From SnakeEyes.Iris Require Import Contract ThreadLocks.
From SnakeEyes.CAPI Require Import Unary Nullary Stack Forward Indexed Binding Status ThreadLocks.
From SnakeEyes.Examples.ThreadLocks Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable errors : platform_errors.
  Variable share held : loc -> Qp -> iProp Σ.
  Variable protected : iProp Σ.

  Lemma wp_allocate client api :
    fntbl_entry client (impl_client_allocate api) -∗
    allocate_api share protected api -∗ allocate_api share protected client.
  Proof.
    iIntros "#Hfn #Hapi !> HP".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "HP").
  Qed.

  Lemma wp_free client api :
    fntbl_entry client (impl_client_free api) -∗
    free_api share protected api -∗ free_api share protected client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h) "Hq".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc h] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "Hq").
  Qed.

  Lemma wp_acquire client api :
    fntbl_entry client (impl_client_acquire api) -∗
    acquire_api errors share held protected api -∗ acquire_api errors share held protected client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h q v flag Hv) "Hq".
    iApply (wp_forward_int i32 _ _ _ _ flag with "Hfn"); first done.
    iApply ("Hapi" $! h q v flag with "[//] Hq").
  Qed.

  Lemma wp_timed client api :
    fntbl_entry client (impl_client_timed api) -∗
    timed_api errors share held protected api -∗ timed_api errors share held protected client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h q timeout flag us intr Htime Hflag) "Hq".
    rewrite /lock_wait in Htime. rewrite /int_flag in Hflag.
    iApply (wp_forward [("receiver", PtrOp); ("timeout", IntOp i64); ("interrupt", IntOp i32)]
      client api [val_of_loc h; timeout; flag] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! h q timeout flag us intr with "[//] [//] Hq").
  Qed.

  Lemma wp_release client api :
    fntbl_entry client (impl_client_release api) -∗
    release_api share held protected api -∗ release_api share held protected client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h q) "Hheld HP".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc h] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "Hheld HP").
  Qed.

  Theorem wp_attempt client acquire release h q :
    fntbl_entry client (impl_client_attempt acquire release) -∗
    acquire_api errors share held protected acquire -∗ release_api share held protected release -∗
    share h q -∗ WP call_ptr client h {{ v,
      ∃ success, ⌜val_to_Z v i32 = Some (bool_code success)⌝ ∗ share h q }}.
  Proof.
    iIntros "Hfn Hapi Hrelease Hq".
    iPoseProof (wp_attempt_calls errors share held protected acquire release h q
      with "Hapi Hrelease Hq") as "Hcalls".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value.
    iApply (wp_wand with "Hcalls"). iIntros (v) "H". iDestruct "H" as (b Hv) "H".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct b; simpl.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (u) "Hq".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha". iExists true. iFrame. iPureIntro. apply (i2v_bool_Some true).
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha". iExists false. iFrame. iPureIntro. apply (i2v_bool_Some false).
  Qed.

  Theorem wp_temporary client alloc free :
    fntbl_entry client (impl_client_temporary alloc free) -∗
    allocate_api share protected alloc -∗ free_api share protected free -∗ protected -∗
    WP Call (Val client) [] {{ v, ∃ success,
      ⌜val_to_Z v i32 = Some (bool_code success)⌝ ∗ protected }}.
  Proof.
    iIntros "Hfn Halloc Hfree HP".
    iPoseProof (wp_temporary_calls share protected alloc free with "Halloc Hfree HP") as "Hcalls".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (m rest ->) "[Hm Hrest]".
    iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->. simpl.
    iExists (λ v, (m ↦|void*| ∗ ∃ success, ⌜val_to_Z v i32 = Some (bool_code success)⌝ ∗ protected)%I).
    iSplitL "Hm Hcalls"; last (iIntros (v) "[Hm H]"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcalls"). iIntros (v) "H".
    iDestruct "H" as (out) "[[%Hout Htest] H]".
    have Hv : val_to_loc v = Some (default NULL_loc out) by destruct out; simpl in *; naive_solver.
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hm"). iIntros (Hm) "Hm".
    wps_bind. iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|exact Hm|exact Hwidth|].
    iNext. iIntros (st) "Hm". rewrite Hcast.
    iApply (wps_if_ptr with "Htest"); first done. destruct out as [h|]; simpl in *.
    - destruct Hout as [_ Hnz].
      rewrite bool_decide_true; last by intros Hnull; rewrite Hnull in Hnz.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last by rewrite Hnull in Hnz.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_wand with "H"). iIntros (u) "HP".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      iFrame "Hm". iExists true. iFrame. iPureIntro. apply (i2v_bool_Some true).
    - rewrite bool_decide_false; last by intros Hnull; apply Hnull.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      iApply wps_return. iSplitL "Hm"; first (iExists v; by iFrame).
      iExists false. iFrame. iPureIntro. apply (i2v_bool_Some false).
  Qed.
End Clients.
