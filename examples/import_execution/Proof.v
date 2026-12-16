From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FrameScopes Evaluation Compilation ImportExecution.
From SnakeEyes.Iris Require Import ImportExecution.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward Reference AsciiConversion
  Compilation ImportExecution.
Require SnakeEyes.CAPI.ExecBinding SnakeEyes.CAPI.ByteBinding.
From SnakeEyes.Examples.ImportExecution Require Import Code.

Definition bytes_client form :=
  match form with
  | NoPaths => impl_client_exec
  | SourcePath => impl_client_exec_ex
  | BothPaths => impl_client_exec_paths
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W A O P E T : Type}.
  Variable m : execution_model W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Lemma wp_object_dispatch model valid client api :
    fntbl_entry client (impl_client_exec_objects api) -∗
    CAPI.ExecBinding.compact model valid runtime receiver owned api -∗
    CAPI.ExecBinding.compact model valid runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (n h p c key co source cached w Hv) "Hn Hh Hp Hc Hw".
    iPoseProof ("Hapi" $! n h p c key co source cached w with "[//] Hn Hh Hp Hc Hw") as "Hcall".
    iApply (wp_forward [("name", PtrOp); ("code", PtrOp); ("path", PtrOp); ("cached", PtrOp)]
      client api [val_of_loc n; val_of_loc h; val_of_loc p; val_of_loc c]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_objects client api :
    fntbl_entry client (impl_client_exec_objects api) -∗
    object_api m runtime receiver owned api -∗ object_api m runtime receiver owned client.
  Proof.
    rewrite !CAPI.ExecBinding.object_equiv. apply wp_object_dispatch.
  Qed.

  Lemma wp_bytes_dispatch model valid form client api :
    fntbl_entry client (bytes_client form api) -∗
    CAPI.ByteBinding.compact model valid runtime receiver owned form api -∗
    CAPI.ByteBinding.compact model valid runtime receiver owned form client.
  Proof.
    iIntros "#Hfn #Hapi !>" (n h p c key co source cached w Hv) "Hn Hh Hp Hc Hw".
    iPoseProof ("Hapi" $! n h p c key co source cached w with "[//] Hn Hh Hp Hc Hw") as "Hcall".
    destruct form.
    - iApply (wp_forward [("name", PtrOp); ("code", PtrOp)] client api
        [val_of_loc n.1; val_of_loc h] with "Hfn Hcall"); [check_forwarder|check_arguments].
    - iApply (wp_forward [("name", PtrOp); ("code", PtrOp); ("path", PtrOp)] client api
        [val_of_loc n.1; val_of_loc h; val_of_loc p.1] with "Hfn Hcall");
        [check_forwarder|check_arguments].
    - iApply (wp_forward [("name", PtrOp); ("code", PtrOp); ("path", PtrOp); ("cached", PtrOp)]
        client api [val_of_loc n.1; val_of_loc h; val_of_loc p.1; val_of_loc c.1]
        with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_bytes form client api :
    fntbl_entry client (bytes_client form api) -∗
    bytes_api m runtime receiver owned form api -∗ bytes_api m runtime receiver owned form client.
  Proof.
    rewrite !CAPI.ByteBinding.bytes_equiv. apply wp_bytes_dispatch.
  Qed.

  Variable cm : compiler W A O E T.
  Local Notation post := (published_post m runtime owned cm).

  Lemma wp_publish client make invoke drop p q source key w :
    evaluator_model cm = engine m ->
    fntbl_entry client (impl_client_publish invoke make drop) -∗
    compile_api cm runtime owned make -∗ bytes_api m runtime receiver owned NoPaths invoke -∗
    decref_spec runtime owned (release (frames (evaluator_model cm))) drop -∗ loan receiver owned -∗
    name p source -∗ name q key -∗ runtime w None -∗
    WP call_pair client p.1 q.1 {{ post p q source key w }}.
  Proof.
    iIntros (Hengine) "Hfn Hmake Hinvoke Hdrop Hloan Hp Hq Hw".
    iPoseProof (wp_publish_start m runtime receiver owned cm make invoke drop p q source
      key w Hengine with "Hmake Hinvoke Hdrop Hloan Hp Hq Hw") as "Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc p.1; val_of_loc q.1] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (c tail ->) "[Hc Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst.
      inversion H1 as [|n ? t2 ? Hn H2]; subst. inversion H2; subst.
      simpl. iDestruct "Hargs" as "(Hs & Hn & _)".
      iExists (λ r, (s ↦|void*| ∗ n ↦|void*| ∗ v ↦|void*| ∗ c ↦|void*| ∗
        post p q source key w r)%I).
      iSplitL "Hs Hn Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hn & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs".
      iApply (wp_ptr_local with "Hn"); first done. iIntros "Hn". iApply @wp_value.
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iDestruct "H" as (code Hz) "[Htest H]".
      have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
      iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hnull]|[%Hnz Hinvoke]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Hn with "Hn") as "Hn".
        iFrame "Hs Hn Hv Hnull". iExists z. by iFrame.
      + rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hn"); first done. iIntros "Hn".
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iDestruct (forget_pointer _ _ Hn with "Hn") as "Hn".
        iApply (wp_wand with "Hinvoke"). iIntros (r) "[%Hr Hdrop]". destruct Hr as [obj Hr].
        have Hlen : has_layout_val r void* by apply val_to_loc_length; eauto.
        have Hmem : mem_cast_id r PtrOp by intros st'; rewrite /mem_cast /= Hr.
        iApply (wps_store _ _ _ PtrOp _ _ Hlen with "Hv"). iIntros (Hv) "Hv".
        wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_deref with "Hv"); [by right|apply val_to_of_loc|exact Hv|exact Hlen|].
        iNext. iIntros (st2) "Hv". rewrite Hmem. iApply wps_return.
        iFrame "Hs Hn Hc Hpost". iExists r. by iFrame.
  Qed.
End Clients.
