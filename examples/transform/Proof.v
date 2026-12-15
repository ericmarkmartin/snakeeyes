From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text TextTransform.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Binary Indexed Ternary Forward Reference Output Text Stack TextTransform.
From SnakeEyes.Examples.Transform Require Import Code.

Definition split_client dir :=
  match dir with FromLeft => impl_client_split | FromRight => impl_client_rsplit end.
Definition partition_client dir :=
  match dir with FromLeft => impl_client_partition | FromRight => impl_client_rpartition end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : transform_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Let tm := text_ops model.

  Lemma wp_split dir client api :
    fntbl_entry client (split_client dir api) -∗ split_spec model runtime receiver owned_ref dir api -∗
    split_spec model runtime receiver owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q i x y s sep limit w Hi Hsep) "Hp Hq Hw".
    have Hbody : split_client dir api = impl_client_split api by destruct dir; done.
    rewrite Hbody.
    iApply (wp_forward [("receiver", PtrOp); ("value", PtrOp); ("limit", IntOp ssize_t)]
      client api [val_of_loc p; val_of_loc q; i] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] [] Hp Hq Hw"); done.
  Qed.

  Lemma wp_partition dir client api :
    fntbl_entry client (partition_client dir api) -∗
    partition_spec model runtime receiver owned_ref dir api -∗
    partition_spec model runtime receiver owned_ref dir client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x y s sep w) "Hp Hq Hw".
    destruct dir; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_splitlines client api :
    fntbl_entry client (impl_client_splitlines api) -∗
    splitlines_spec model runtime receiver owned_ref api -∗
    splitlines_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i x s flag w Hi) "Hp Hw".
    iApply (wp_forward_int i32 _ _ _ _ flag with "Hfn"); first done.
    iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_replace client api :
    fntbl_entry client (impl_client_replace api) -∗ replace_spec model runtime receiver owned_ref api -∗
    replace_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r i x y z s old new limit w Hi) "Hp Hq Hr Hw".
    iApply (wp_forward [("receiver", PtrOp); ("old", PtrOp); ("replacement", PtrOp);
      ("limit", IntOp ssize_t)] client api [val_of_loc p; val_of_loc q; val_of_loc r; i]
      with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hp Hq Hr Hw"); done.
  Qed.

  Lemma wp_join client api :
    fntbl_entry client (impl_client_join api) -∗ join_spec model runtime receiver owned_ref api -∗
    join_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x y sep w Hsep) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_percent client api :
    fntbl_entry client (impl_client_format api) -∗ percent_spec model runtime receiver owned_ref api -∗
    percent_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x args s w) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_translate client api :
    fntbl_entry client (impl_client_translate api) -∗
    translate_spec model runtime receiver owned_ref api -∗
    translate_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r x table s errors w) "Hp Hq Hr Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "Hp Hq Hr Hw").
  Qed.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition lend := object_loan receiver owned_ref wp_if_precond.
  Definition rejoin_action := Runtime.TextTransform.rejoin_action model release FromLeft.
  Definition rejoin_post := rejoin_result model runtime receiver owned_ref release FromLeft.

  Lemma wp_rejoin client join split dec p q i x y s sep limit w :
    val_to_Z i ssize_t = Some limit -> string_view tm w y sep ->
    fntbl_entry client (impl_client_rejoin join split dec) -∗
    split_spec model runtime receiver owned_ref FromLeft split -∗
    join_spec model runtime receiver owned_ref join -∗
    decref_spec runtime owned_ref release dec -∗ lend -∗
    text_arg tm receiver p w x s -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP Call (Val client) [Val p; Val q; Val i] {{ rejoin_post p q x y sep limit s w }}.
  Proof.
    iIntros (Hi Hsep) "Hfn #Hsplit #Hjoin #Hdec #Hlend Hp Hq Hw".
    iPoseProof (wp_rejoin_calls model runtime receiver owned_ref release FromLeft
      join split dec p q i x y s sep limit w Hi Hsep with "Hsplit Hjoin Hdec Hlend Hp Hq Hw") as "H".
    have Hlen := val_to_Z_length _ _ _ Hi.
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q; i] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; first apply val_of_loc_n_length.
      constructor; [exact Hlen|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (res rest ->) "[Hres Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (slot tail ->) "[Hslot Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|a ? t1 ? Ha H1]; subst. inversion H1 as [|b ? t2 ? Hb H2]; subst.
      inversion H2 as [|k ? t3 ? Hk H3]; subst. inversion H3; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hk & _)".
      iExists (λ v, ((a ↦|void*| ∗ b ↦|void*| ∗ k ↦|it_layout ssize_t|) ∗
        res ↦|void*| ∗ slot ↦|void*| ∗ rejoin_post p q x y sep limit s w v)%I).
      iSplitL "Ha Hb Hk Hres Hslot H"; last first.
      { iIntros (v) "((Ha & Hb & Hk) & Hres & Hslot & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
      iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
      iApply (wp_int_local _ _ _ limit with "Hk"); [done|done|]. iIntros "Hk".
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
      iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (r Hv) "[Htest H]". destruct (ptr_layout _ _ Hv) as [Hptr Hcast].
      iApply (wps_store _ _ _ PtrOp _ _ Hptr with "Hslot"). iIntros (Hslot) "Hslot".
      wps_bind. iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|exact Hptr|].
      iNext. iIntros (st) "Hslot". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hnull]|[%Hnz Hjoincall]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|exact Hslot|exact Hptr|].
        iNext. iIntros (st') "Hslot". rewrite Hcast. iApply wps_return.
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iFrame "Ha Hb Hk Hres". iSplitL "Hslot"; first by iExists v; iFrame.
        by iApply "Hnull".
      + rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
        iApply (wp_ptr_local with "Hslot"); first done. iIntros "Hslot".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wp_wand with "Hjoincall"). iIntros (u) "[%Hu Hdrop]".
        destruct Hu as [obj Hu]. destruct (ptr_layout _ _ Hu) as [Hwidth Hucast].
        iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hres"). iIntros (Hres) "Hres".
        wps_bind. iApply (wp_call_pointer with "Hslot"); first done. iIntros "Hslot".
        iDestruct (forget_pointer _ _ Hslot with "Hslot") as "Hslot".
        iApply (wp_wand with "Hdrop"). iIntros (ignored) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_deref with "Hres"); [by right|apply val_to_of_loc|exact Hres|exact Hwidth|].
        iNext. iIntros (st') "Hres". rewrite Hucast. iApply wps_return.
        iFrame "Ha Hb Hk Hslot Hpost". iExists u. by iFrame.
  Qed.

  Definition yields_text := Runtime.TextTransform.yields_text model.
  Definition release_preserves_joined := Runtime.TextTransform.release_preserves_joined model release.

  Corollary wp_rejoin_text client join split dec p q i x y s sep limit w :
    release_preserves_joined ->
    val_to_Z i ssize_t = Some limit -> string_view tm w y sep ->
    fntbl_entry client (impl_client_rejoin join split dec) -∗
    split_spec model runtime receiver owned_ref FromLeft split -∗
    join_spec model runtime receiver owned_ref join -∗
    decref_spec runtime owned_ref release dec -∗ lend -∗
    text_arg tm receiver p w x s -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP Call (Val client) [Val p; Val q; Val i] {{ v, receiver p x ∗ live_argument receiver q (Some y) ∗
      object_post runtime owned_ref (yields_text s) v }}.
  Proof.
    iIntros (Hstable Hi Hsep) "Hfn Hsplit Hjoin Hdec Hlend Hp Hq Hw".
    iPoseProof (wp_rejoin client join split dec p q i x y s sep limit w Hi Hsep
      with "Hfn Hsplit Hjoin Hdec Hlend Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after Haction) "Hout".
    iExists out, after. iFrame. iPureIntro. eapply Runtime.TextTransform.rejoin_text; eassumption.
  Qed.

  Corollary wp_percent_string client api p q fmt arg s w :
    string_view tm w arg s -> exact_string tm w arg = true ->
    Indexed.contents (arrays model) Indexed.TuplePayload w arg = None ->
    fntbl_entry client (impl_client_format api) -∗ percent_spec model runtime receiver owned_ref api -∗
    text_arg tm receiver p w fmt [37;115] -∗ receiver q arg -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p fmt ∗ receiver q arg ∗
      object_post runtime owned_ref (yields_text s) v }}.
  Proof.
    iIntros (Hs Hx Htuple) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_percent with "Hfn Hapi") as "#Hclient".
    by iApply (wp_percent_string_call model runtime receiver owned_ref client
      p q fmt arg s w Hs Hx Htuple with "Hclient Hp Hq Hw").
  Qed.
End Clients.
