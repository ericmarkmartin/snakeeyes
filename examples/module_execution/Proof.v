From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Modules ModuleDef ExtensionDef
  ModuleCreation ModuleExecution.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Binary Stack StackPair Reference Binding
  Status Exception StatusCapture ModuleDef ExtensionDef ModuleCreation ModuleExecution.
From SnakeEyes.Examples.ModuleExecution Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : execution W O loc Fn E.
  Variable env : profile Σ Fn.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable owned_error : loc -> E -> iProp Σ.
  Let cm := construction m.
  Let em := ext cm.
  Let exec := exec_api m env runtime receiver.

  Lemma wp_exec client api :
    fntbl_entry client (impl_client_exec api) -∗ exec api -∗ exec client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p d x w Hadmit) "Hp Hd Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[//] Hp Hd Hw").
  Qed.

  Lemma wp_error client api take p d x w :
    admissible m w d x ->
    fntbl_entry client (impl_client_error take api) -∗ exec api -∗
    get_raised_spec runtime owned_error take -∗
    receiver p x -∗ declaration env d (body em d) -∗ runtime w None -∗
    WP call_pair client p d {{ error_post m env runtime receiver owned_error p d x w }}.
  Proof.
    iIntros (Hadmit) "Hfn Hapi Htake Hp Hd Hw".
    iApply (wp_capture_pair _ api take with "Hfn").
    iApply (wp_error_calls _ _ _ _ _ _ _ _ _ _ _ Hadmit with "Hapi Htake Hp Hd Hw").
  Qed.

  Variable typ : loc.
  Let release := release_value (module_ops em).
  Let limit := max_int ssize_t.

  Theorem wp_load client make api drop d p spec w :
    can_init (numbers em) limit d w -> safe_load m limit d spec w ->
    fntbl_entry client (impl_client_load api make drop) -∗
    from_spec_api cm typ env runtime receiver owned make -∗ exec api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    header (numbers em) typ w d -∗ declaration env d (body em d) -∗
    receiver p spec -∗ runtime w None -∗
    WP call_pair client d p {{ loaded_result m env runtime receiver owned typ d p spec w }}.
  Proof.
    iIntros (Hinit Hsafe) "Hfn Hmake Hexec Hdrop Hloan Hbase Hdecl Hp Hw".
    iPoseProof (wp_load_calls m env runtime receiver owned typ make api drop d p spec w
      Hinit Hsafe with "Hmake Hexec Hdrop Hloan Hbase Hdecl Hp Hw") as "Hstart".
    iApply (wp_pair_local (void*) "receiver" "value" "module" with "Hfn"); [done|done|done|].
    iIntros (a b t Ha Hb) "Ha Hb Ht".
    iApply wps_goto. { rewrite /pair_local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply @wp_value. iApply (wp_wand with "Hstart"). iIntros (v) "H".
    iDestruct "H" as "[[%Hv Hnull]|H]".
    - change (val_to_loc v = Some NULL_loc) in Hv.
      have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Ht"). iIntros (Ht) "Ht".
      wps_bind. iApply (wp_deref with "Ht"); [by right|apply val_to_of_loc|exact Ht|done|].
      iNext. iIntros (st) "Ht". rewrite Hcast.
      iApply (wps_if_ptr with "[]"); [exact Hv|iApply wp_if_precond_null|].
      rewrite bool_decide_false; last by intros H; apply H.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_return. iFrame "Hb".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Ht"; first by iExists v; iFrame.
      iApply "Hnull". iPureIntro. apply val_to_of_loc.
    - iDestruct "H" as (h [Hv Hnz]) "[Htest Hexec]".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
      iIntros (Ht) "Ht". wps_bind.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wps_if_ptr with "Htest"); first apply val_to_of_loc.
      rewrite bool_decide_true; last by intros ->.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wp_wand with "Hexec"). iIntros (code) "H".
      iDestruct "H" as (out Hz) "H".
      iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [[]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
        iApply wps_return. iFrame "Ha Hb H". by iApply (forget_pointer with "Ht").
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
        iDestruct (forget_pointer _ _ Ht with "Ht") as "Ht".
        iApply (wp_wand with "H"). iIntros (ignored) "Hnull".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Ha Hb Ht".
        iApply "Hnull". iPureIntro. apply val_to_of_loc.
  Qed.
End Clients.
