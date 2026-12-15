From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Stack Protocol.
From SnakeEyes.Examples.Protocol Require Import Code.

Definition check_client check :=
  match check with
  | CheckCallable => impl_client_callable
  | CheckSequence => impl_client_sequence
  | CheckMapping => impl_client_mapping
  | CheckNumber => impl_client_number
  | CheckIndex => impl_client_index
  | CheckIterator => impl_client_iterator
  | CheckAsyncIterator => impl_client_async_iterator
  | CheckBuffer => impl_client_buffer
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable capabilities : World -> Object -> capability -> bool.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Lemma wp_protocol_client check client api p o w err :
    fntbl_entry client (check_client check api) -∗
    check_spec capabilities runtime receiver check api -∗ receiver p o -∗ runtime w err -∗
    WP call_ptr client p {{ check_post capabilities runtime receiver check p o w err }}.
  Proof.
    iIntros "Hclient #Hapi Hp Hw".
    destruct check; iApply (wp_forward_ptr with "Hclient"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Corollary wp_number_for_index client api p o w err :
    supports CheckIndex (capabilities w o) = true ->
    fntbl_entry client (impl_client_number api) -∗
    check_spec capabilities runtime receiver CheckNumber api -∗ receiver p o -∗ runtime w err -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗ receiver p o ∗ runtime w err }}.
  Proof.
    iIntros (Hindex) "Hclient Hapi Hp Hw".
    iPoseProof (wp_protocol_client CheckNumber with "Hclient Hapi Hp Hw") as "Hcall".
    by rewrite /check_post (index_is_numeric _ Hindex).
  Qed.
  Theorem wp_index_number client index number :
    fntbl_entry client (impl_client_index_number index number) -∗
    check_spec capabilities runtime receiver CheckIndex index -∗
    check_spec capabilities runtime receiver CheckNumber number -∗
    check_spec capabilities runtime receiver CheckIndex client.
  Proof.
    iIntros "#Hfn #Hindex #Hnumber !>" (p o w err) "Hp Hw".
    iPoseProof (wp_index_number_calls capabilities runtime receiver index number p o w err
      with "Hindex Hnumber Hp Hw") as "Hcalls".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". rewrite /pointer_blocks.
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (v) "H". iDestruct "H" as (b Hv) "H".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct b; simpl.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. } iNext. simpl.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (u) "Hpost". iApply wps_return.
      iFrame "Hpost". by iApply (forget_pointer with "Ha").
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.
End Clients.
