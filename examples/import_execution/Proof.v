From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FrameScopes Evaluation Compilation ImportExecution.
From SnakeEyes.Iris Require Import ImportExecution.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward Reference AsciiConversion
  Compilation ImportExecution WithTemporary.
Require SnakeEyes.CAPI.ExecBinding SnakeEyes.CAPI.ByteBinding SnakeEyes.CAPI.PublishBinding.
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

  Lemma wp_publish_body client make invoke drop p q (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_publish invoke make drop) -∗
    WP call_compile make (p,q,i2v 257 i32) {{ temporary_steps (call_pair invoke q.1) drop Φ }} -∗
    WP call_pair client p.1 q.1 {{ Φ }}.
  Proof.
    iIntros "Hfn Hstart".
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
        Φ r)%I).
      iSplitL "Hs Hn Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hn & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs".
      iApply (wp_ptr_local with "Hn"); first done. iIntros "Hn". iApply @wp_value.
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_choose_pointer (call_pair invoke q.1) drop Φ with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Hn with "Hn") as "Hn".
        iFrame "Hs Hn Hv Hc". iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + iIntros (code Hc) "Hc Hinvoke".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hn"); first done. iIntros "Hn".
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iDestruct (forget_pointer _ _ Hn with "Hn") as "Hn".
        iApply (wp_wand with "Hinvoke"). iIntros (r) "Hsaved".
        iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.

  Lemma wp_publish_dispatch model valid client make invoke drop p q source key w :
    ModulePublish.ready model valid ->
    fntbl_entry client (impl_client_publish invoke make drop) -∗
    CAPI.PublishBinding.make_api model runtime owned make -∗
    CAPI.ByteBinding.compact (ModulePublish.module_ops model) valid runtime receiver owned
      NoPaths invoke -∗
    decref_spec runtime owned (ModulePublish.release_code model) drop -∗ loan receiver owned -∗
    name p source -∗ name q key -∗ runtime w None -∗
    WP call_pair client p.1 q.1 {{ CAPI.PublishBinding.post model runtime owned p q source key w }}.
  Proof.
    iIntros (Hready) "Hfn Hmake Hinvoke Hdrop Hloan Hp Hq Hw".
    iApply (wp_publish_body client make invoke drop p q with "Hfn").
    by iApply (CAPI.PublishBinding.wp_start model valid runtime receiver owned make invoke drop
      p q source key w Hready with "Hmake Hinvoke Hdrop Hloan Hp Hq Hw").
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
    iPoseProof (CAPI.PublishBinding.make_projection m cm runtime owned make with "Hmake")
      as "Hmake".
    iEval (rewrite CAPI.ByteBinding.bytes_equiv) in "Hinvoke".
    iPoseProof (wp_publish_dispatch _ _ client make invoke drop p q source key w
      (ModulePublish.project_ready m cm Hengine) with "Hfn Hmake Hinvoke Hdrop Hloan Hp Hq Hw")
      as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". by rewrite -CAPI.PublishBinding.post_equiv.
  Qed.
End Clients.
