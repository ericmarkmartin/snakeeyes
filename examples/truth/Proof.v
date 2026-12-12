From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.CAPI Require Import Unary Truth.
From SnakeEyes.Examples.Truth Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable slots : World -> Object -> option Slot * option Slot.
  Variable invoke_bool : Slot -> Object -> World -> api_result bool Exception -> World -> Prop.
  Variable invoke_len : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Lemma wp_truth_client op client api p o w :
    fntbl_entry client (match op with IsTrue => impl_client_truth api
                                    | LogicalNot => impl_client_not api end) -∗
    truth_spec slots invoke_bool invoke_len runtime receiver op api -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ truth_post slots invoke_bool invoke_len runtime receiver op p o w }}.
  Proof.
    iIntros "Hclient #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hclient"); iApply ("Hapi" with "Hp Hw").
  Qed.
End Clients.
