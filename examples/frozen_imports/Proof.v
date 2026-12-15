From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ImportExecution FrozenImports.
From SnakeEyes.CAPI Require Import Unary Stack Branch Status ImportCache FrozenImports.
From SnakeEyes.Examples.FrozenImports Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W A O P E : Type}.
  Variable m : frozen_model W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Lemma wp_object client api :
    fntbl_entry client (impl_client_frozen api) -∗
    object_api m runtime receiver api -∗ object_api m runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p key w Hsafe) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Lemma wp_bytes client api :
    fntbl_entry client (impl_client_frozen_bytes api) -∗
    bytes_api m runtime api -∗ bytes_api m runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p key w Hsafe) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Lemma wp_load client api get p key w :
    safe m (Some key) w ->
    fntbl_entry client (impl_client_load get api) -∗
    object_api m runtime receiver api -∗ get_api (registry (execution m)) runtime receiver owned get -∗
    receiver p key -∗ runtime w None -∗
    WP call_ptr client p {{ loaded_post m runtime receiver owned p key w }}.
  Proof.
    iIntros (Hsafe) "Hfn Hapi Hget Hp Hw".
    iPoseProof (wp_start m runtime receiver owned api get p key w Hsafe
      with "Hapi Hget Hp Hw") as "Hstart".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto. { rewrite /pointer_blocks lookup_fmap. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_left_operand. iApply (wp_call_pointer with "Ha"); first done.
    iIntros "Ha". iApply (wp_wand with "Hstart"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "H".
    iApply (wp_int_eq _ _ _ _ 1); [exact Hv|apply (i2v_bool_Some true)|].
    iNext. iApply wps_if; first apply i2v_bool_Some.
    rewrite /pointer_blocks. destruct out as [[]|e]; simpl.
    { iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (r) "Hpost". iApply wps_return.
      iFrame "Hpost". by iApply (forget_pointer with "Ha"). }
    all: iApply wps_goto; [rewrite lookup_fmap; reflexivity|];
         iNext; iApply wps_goto; [rewrite lookup_fmap; reflexivity|];
         iNext; iApply wps_return; iFrame "H"; by iApply (forget_pointer with "Ha").
  Qed.
End Clients.
