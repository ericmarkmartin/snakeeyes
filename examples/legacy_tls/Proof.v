From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadLocal LegacyTLS.
From SnakeEyes.Iris Require Import Contract ThreadLocal LegacyTLS.
From SnakeEyes.CAPI Require Import Nullary Stack Forward Branch IntBranch Binding ThreadLocal LegacyTLS.
From SnakeEyes.Examples.LegacyTLS Require Import Code.

Section Clients.
  Context {K : Type} `{Countable Native, !refinedcG Σ}.
  Variable platform : legacy_platform.
  Variable policy : clear_policy.
  Variable handles : legacy_handles K.
  Variable key : K -> Qp -> key_phase -> iProp Σ.
  Variable freed : K -> iProp Σ.
  Variable running : worker_id Native -> iProp Σ.
  Variable cell : K -> nat -> worker_id Native -> loc -> iProp Σ.
  Variable worker : worker_id Native.
  Local Notation code := (key_value handles).

  Lemma wp_create client api :
    fntbl_entry client (impl_client_create api) -∗
    tls_create_api platform handles key cell api -∗ tls_create_api platform handles key cell client.
  Proof.
    iIntros "#Hfn #Hapi !>" (workers).
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" $! workers).
  Qed.

  Lemma wp_delete client api :
    fntbl_entry client (impl_client_delete api) -∗
    tls_delete_api handles key freed api -∗ tls_delete_api handles key freed client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k) "H". have Hv := key_decodes handles k.
    iApply (wp_forward_void [("key", IntOp i32)] client api [code k] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "H").
  Qed.

  Lemma wp_set client api :
    fntbl_entry client (impl_client_set api) -∗
    tls_set_api handles key running cell worker api -∗
    tls_set_api handles key running cell worker client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k q n old a) "H". have Hv := key_decodes handles k.
    iApply (wp_forward [("key", IntOp i32); ("value", PtrOp)] client api
      [code k; val_of_loc a] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! k q n old a with "H").
  Qed.

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    tls_get_api handles key running cell worker api -∗
    tls_get_api handles key running cell worker client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k q n a) "H". have Hv := key_decodes handles k.
    iApply (wp_forward [("key", IntOp i32)] client api [code k] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "H").
  Qed.

  Lemma wp_clear client api :
    fntbl_entry client (impl_client_clear api) -∗
    tls_clear_api policy handles key running cell worker api -∗
    tls_clear_api policy handles key running cell worker client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k q old) "H". have Hv := key_decodes handles k.
    iApply (wp_forward_void [("key", IntOp i32)] client api [code k] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "H").
  Qed.

  Lemma wp_reinit client api :
    fntbl_entry client (impl_client_reinit api) -∗
    tls_reinit_api api -∗ tls_reinit_api client.
  Proof.
    iIntros "#Hfn #Hapi !>".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|done].
  Qed.

  Theorem wp_clear_then_get client clear get k q old :
    fntbl_entry client (impl_client_clear_then_get clear get) -∗
    tls_clear_api policy handles key running cell worker clear -∗
    tls_get_api handles key running cell worker get -∗ access key running cell k q 0 worker old -∗
    WP key_call handles client k {{ clear_get_post policy key running cell worker k q old }}.
  Proof.
    iIntros "Hfn Hclear Hget H".
    iPoseProof (wp_clear_get_calls policy handles key running cell worker clear get k q old
      with "Hclear Hget H") as "Hcalls".
    have Hv := key_decodes handles k.
    iApply (wp_call (val_of_loc client) [code k] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ v, (a ↦|it_layout i32| ∗ clear_get_post policy key running cell worker k q old v)%I).
      iSplitL "Ha Hcalls"; last (iIntros (v) "[Ha H]"; by iFrame).
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hcalls"). iIntros (u) "Hget".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hget"). iIntros (v) "H". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". by iFrame.
  Qed.

  Theorem wp_probe client create del :
    fntbl_entry client (impl_client_probe create del) -∗
    tls_create_api platform handles key cell create -∗ tls_delete_api handles key freed del -∗
    WP Call (Val client) [] {{ probe_post platform freed }}.
  Proof.
    iIntros "Hfn Hcreate Hdel".
    iPoseProof (wp_probe_calls platform handles key freed cell create del
      with "Hcreate Hdel") as "Hcalls".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (a rest ->) "[Ha Hrest]".
    iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->. simpl.
    iExists (λ v, (a ↦|it_layout i32| ∗ probe_post platform freed v)%I).
    iSplitL "Ha Hcalls"; last (iIntros (v) "[Ha H]"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcalls"). iIntros (v) "H".
    iDestruct "H" as (out Hcan Hout) "H".
    have Hv := assigned_decodes handles v out Hout.
    have Hwidth := val_to_Z_length _ _ _ Hv.
    iApply (wps_store _ _ _ (IntOp i32) _ _ Hwidth with "Ha"). iIntros (Ha) "Ha".
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_int_lt _ _ _ _ 0); [exact Hv|apply (i2v_bool_Some false)|].
    iNext. iApply wps_if; first apply i2v_bool_Some.
    destruct out as [k|].
    - have Hpos := key_nonnegative handles k.
      have Hge : ¬ legacy_number (key_number handles) (Some k) < 0 by simpl; lia.
      rewrite (bool_decide_false _ Hge). simpl.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      rewrite /legacy_assigned in Hout. subst v.
      iApply (wp_wand with "H"). iIntros (u) "Hfreed".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". iFrame "Ha".
      iExists (Some k). iFrame. iSplit; first done. iPureIntro. apply (i2v_bool_Some true).
    - simpl. iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      iApply wps_return. iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". iFrame "Ha".
      iExists None. iSplit; first done. iSplit; last done. iPureIntro. apply (i2v_bool_Some false).
  Qed.
End Clients.
