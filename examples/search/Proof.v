From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Binary Search Stack StackPair Branch IntBranch.
From SnakeEyes.Examples.Search Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Cursor Exception : Type}.
  Variable model : search_model World Object Cursor Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition search_client op :=
    match op with
    | Contains => impl_client_contains
    | Count => impl_client_count
    | FirstIndex => impl_client_index
    end.

  Lemma wp_search_client op client api p q seq needle w :
    fntbl_entry client (search_client op api) -∗ search_spec model runtime receiver op api -∗
    receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair client p q {{ search_post model runtime receiver op p q seq needle w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hq Hw".
    destruct op; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_in_client client api p q seq needle w :
    fntbl_entry client (impl_client_in api) -∗ search_spec model runtime receiver Contains api -∗
    receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair client p q {{ search_post model runtime receiver Contains p q seq needle w }}.
  Proof. apply (wp_search_client Contains). Qed.

  Theorem wp_count_if_present client test count p q seq needle w :
    fntbl_entry client (impl_client_count_if_present test count) -∗
    search_spec model runtime receiver Contains test -∗
    search_spec model runtime receiver Count count -∗
    receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair client p q {{ count_post model runtime receiver p q seq needle w }}.
  Proof.
    iIntros "Hfn Htest Hcount Hp Hq Hw".
    iPoseProof (wp_count_if_present_calls model runtime receiver test count p q seq needle w
      with "Htest Hcount Hp Hq Hw") as "Hcalls".
    iApply (wp_pair_local (it_layout i32) "receiver" "value" "present" with "Hfn");
      [done|done|done|].
    iIntros (a b m Ha Hb) "Ha Hb Hm". rewrite /pair_local_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcalls"). iIntros (v) "H". iDestruct "H" as (k Hv) "H".
    iApply (wps_store _ _ _ (IntOp i32) _ _ (val_to_Z_length _ _ _ Hv) with "Hm").
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
    iApply (wp_int_lt _ _ _ _ 1); [exact Hv|done|].
    iNext. iApply wps_if; first apply i2v_bool_Some.
    iDestruct "H" as "[[%Hk Hreturn]|[-> Hcount]]".
    - rewrite (bool_decide_true (k < 1)); last lia. simpl.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
      have Hfit : k ∈ ssize_t by destruct Hk as [-> | ->].
      destruct (val_of_Z_is_Some (val_to_byte_prov v) ssize_t k Hfit) as [r Hr].
      iApply (wp_cast_int _ _ r k); [exact Hv|done|]. iNext. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm". iFrame "Hm".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
      iApply "Hreturn". iPureIntro. exact (val_to_of_Z _ _ _ _ Hr).
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hcount"). iIntros (r) "Hpost". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm". iFrame "Hm Hpost".
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
