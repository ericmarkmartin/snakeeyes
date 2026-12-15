From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result FileObjects.
From SnakeEyes.Iris Require Import Contract FileObjects.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack Forward Reference Binding Status FileObjects.
From SnakeEyes.Examples.FileObjects Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : file_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_open client api :
    fntbl_entry client (impl_client_open api) -∗
    open_api model runtime owned_ref api -∗ open_api model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (args req w) "Ha Hw".
    iDestruct "Ha" as "[%Hint Hnames]".
    iPoseProof ("Hapi" $! args req w with "[Hnames] Hw") as "Hcall"; first by iFrame.
    destruct Hint as [Hfd [Hbuf [close [Hclose _]]]]. unfold int_arg in *.
    iApply (wp_forward [("fd", IntOp i32); ("name", PtrOp); ("mode", PtrOp);
      ("buffering", IntOp i32); ("encoding", PtrOp); ("errors", PtrOp);
      ("newline", PtrOp); ("closefd", IntOp i32)] client api
      [c_fd args; val_of_loc (c_name args); val_of_loc (c_mode args).1; c_buffering args;
       val_of_loc (c_encoding args).1; val_of_loc (c_errors args).1;
       val_of_loc (c_newline args).1; c_closefd args] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_line client api :
    fntbl_entry client (impl_client_line api) -∗
    line_api model runtime receiver owned_ref api -∗ line_api model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p v] [file n] w) "[Hp %Hv] Hw".
    iApply (wp_forward_int i32 _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" $! (p,v) (file,n) w with "[Hp] Hw"). by iFrame.
  Qed.

  Lemma wp_descriptor client api :
    fntbl_entry client (impl_client_descriptor api) -∗
    descriptor_api model runtime receiver api -∗ descriptor_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_object client api :
    fntbl_entry client (impl_client_object api) -∗
    object_api model runtime receiver api -∗ object_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[p q] v] [[x f] flags] w) "(Hp & Hq & %Hv) Hw".
    iPoseProof ("Hapi" $! (p,q,v) (x,f,flags) w with "[Hp Hq] Hw") as "Hcall";
      first by iFrame.
    simpl in Hv. unfold int_arg in Hv.
    iApply (wp_forward [("item", PtrOp); ("file", PtrOp); ("flags", IntOp i32)] client api
      [val_of_loc p; val_of_loc q; v] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_text client api :
    fntbl_entry client (impl_client_text api) -∗
    text_api model runtime receiver api -∗ text_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi". iSplit.
    - iDestruct "Hapi" as "[#Hwrite _]". iIntros "!>" (p x w) "Hp Hw".
      iApply (wp_forward_pair with "Hfn"). iApply ("Hwrite" with "Hp Hw").
    - iDestruct "Hapi" as "[_ #Hskip]". iIntros "!>" (p h w e) "Hw".
      iApply (wp_forward_pair with "Hfn"). iApply ("Hskip" with "Hw").
  Qed.

  Definition echo_result h f w v :=
    (live_argument receiver h (Some f) ∗ status_post runtime (echo model f w) v)%I.

  Lemma wp_echo client get write drop h f w :
    fntbl_entry client (impl_client_echo get write drop) -∗
    line_api model runtime receiver owned_ref get -∗ object_api model runtime receiver write -∗
    decref_spec runtime owned_ref (release model) drop -∗ borrow_line receiver owned_ref -∗
    live_argument receiver h (Some f) -∗ runtime w None -∗
    WP call_ptr client h {{ echo_result h f w }}.
  Proof.
    iIntros "Hfn Hget Hwrite Hdrop Hborrow Hh Hw".
    iPoseProof (wp_echo_start model runtime receiver owned_ref get write drop h f w
      with "Hget Hwrite Hdrop Hborrow Hh Hw") as "Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc h] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (p rest ->) "[Hp Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (m tail ->) "[Hm Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1; subst.
      simpl. iDestruct "Hargs" as "[Ha _]".
      iExists (λ z, (a ↦|void*| ∗ p ↦|void*| ∗ m ↦|it_layout i32| ∗ echo_result h f w z)%I).
      iSplitL "Ha Hp Hm Hstart"; last first.
      { iIntros (z) "(Ha & Hp & Hm & Hz)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value.
      iApply (wp_wand with "Hstart"). iIntros (v) "H".
      iDestruct "H" as (line Hv) "[Htest H]".
      have Hlayout_v : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hlayout_v with "Hp").
      iIntros (Hp) "Hp". wps_bind.
      iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|exact Hp|exact Hlayout_v|].
      iNext. iIntros (st1) "Hp". rewrite Hcast.
      iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hfailed]|[%Hnz Hcall]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iFrame "Ha Hm". iSplitL "Hp". { iExists v. by iFrame. }
        iDestruct "Hfailed" as (e) "[$ H]". iDestruct "H" as (after He) "Hw".
        iExists (Raised e), after. by iFrame.
      + rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|exact Hp|exact Hlayout_v|].
        iNext. iIntros (st2) "Hp". rewrite Hcast.
        destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
        iApply (wp_deref with "Ha");
          [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
        iNext. iIntros (st3) "Ha". rewrite mem_cast_id_loc. iApply @wp_value.
        iApply (wp_wand with "Hcall"). iIntros (z) "H".
        iDestruct "H" as (out Hz) "Hdrop".
        have Hwidth := val_to_Z_length _ _ _ Hz.
        iApply (wps_store _ _ _ (IntOp i32) _ _ Hwidth with "Hm"). iIntros (Hm) "Hm".
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|exact Hp|exact Hlayout_v|].
        iNext. iIntros (st4) "Hp". rewrite mem_cast_id_loc.
        iApply (wp_wand with "Hdrop"). iIntros (ignored) "[Hh H]".
        iDestruct "H" as (after He) "Hw".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_int_local _ _ _ _ _ Hm Hz with "Hm"). iIntros "Hm".
        iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hp with "Hp") as "Hp".
        iDestruct (forget_int _ _ _ _ Hm Hz with "Hm") as "Hm".
        iFrame "Ha Hp Hm Hh". iExists out, after. rewrite int_result_equiv. by iFrame.
  Qed.
End Clients.
