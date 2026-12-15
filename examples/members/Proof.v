From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DescriptorDefs MemberType Members.
From SnakeEyes.Iris Require Import Contract Members.
From SnakeEyes.CAPI Require Import Binary Ternary Stack StackThree Branch IntBranch
  Reference DescriptorDefs Members.
From SnakeEyes.Examples.Members Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W B O D E : Type}.
  Variable m : member_model W B O D E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable storage : W -> loc -> B -> member_def -> iProp Σ.
  Variable N : namespace.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation get := (get_api m runtime storage N owned).
  Local Notation put := (set_api m runtime storage N receiver).

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗ get api -∗ get client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q b d w) "Hs #Hd Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hs Hd Hw").
  Qed.

  Lemma wp_set client api :
    fntbl_entry client (impl_client_set api) -∗ put api -∗ put client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q h b d x w) "Hs #Hd Hx Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn"); [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "Hs Hd Hx Hw").
  Qed.

  Lemma wp_set_get client write read p q h base d x w :
    fntbl_entry client (impl_client_set_get read write) -∗
    put write -∗ get read -∗ slot m storage w p base d -∗ member_entry N q d -∗
    live_argument receiver h x -∗ runtime w None -∗
    WP set_call client (p,q,h) {{ pair_result m runtime storage receiver owned p h base d x w }}.
  Proof.
    iIntros "Hfn Hput Hread Hs #Hd Hx Hw".
    iPoseProof (wp_set_get_calls m runtime storage N receiver owned write read p q h base d x w
      with "Hput Hread Hs Hd Hx Hw") as "H".
    iApply (wp_three_pointers "receiver" "key" "value" with "Hfn"); [done|done|done|].
    iIntros (a b c Ha Hb Hc) "Ha Hb Hc".
    iApply wps_goto. { rewrite /three_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv) "H".
    iApply (wp_int_lt _ _ _ _ 0); [exact Hv|apply (i2v_bool_Some false)|].
    iNext. iApply wps_if; first apply i2v_bool_Some.
    destruct out as [[]|e]; simpl.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "H"). iIntros (v') "H". iApply wps_return.
      iFrame "Hc H". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iApply (forget_pointer with "Hb").
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. rewrite /subst_stmt /subst_l /subst /=.
      iApply wps_return. iFrame "Hc H".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iApply (forget_pointer with "Hb").
  Qed.

  Variable address : B -> loc.
  Local Notation word := (long_slot m address).

  Theorem wp_read_back client api p q h base d x w :
    relative d = false -> read_only d = false ->
    fntbl_entry client (impl_client_read_back api) -∗
    set_api m runtime word N receiver api -∗ slot m word w p base d -∗
    member_entry N q d -∗ live_argument receiver h (Some x) -∗ runtime w None -∗
    WP set_call client (p,q,h) {{ read_back_post m runtime receiver address p h base d x w }}.
  Proof.
    iIntros (Hrel Hro) "Hfn Hput Hs #Hd Hx Hw".
    iPoseProof (wp_store_long m runtime N receiver address api p q h base d x w Hrel Hro
      with "Hput Hs Hd Hx Hw") as "H".
    iApply (wp_three _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "H"). iIntros (status) "H".
    iDestruct "H" as (v n [Hp Hv]) "[Hp Hback]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hp Hv with "Hp"). iIntros "Hp".
    iApply wps_return. iSpecialize ("Hback" with "Hp"). iFrame "Hback".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iApply (forget_pointer with "Hc").
  Qed.
End Clients.
