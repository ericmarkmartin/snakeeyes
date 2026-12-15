From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dispatch Number.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Number Reference WithTemporary.
From SnakeEyes.Examples.Number Require Import Code.

Definition number_client op :=
  match op with
  | Positive => impl_client_positive
  | Negative => impl_client_negative
  | Absolute => impl_client_absolute
  | Invert => impl_client_invert
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable lookup : unary_number -> World -> Object -> option Slot.
  Variable unsupported : unary_number -> Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World -> api_result Object Exception -> World -> Prop.

  Lemma wp_number_client op client api p o w :
    fntbl_entry client (number_client op api) -∗
    number_spec runtime receiver owned_ref lookup unsupported invoke op api -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ number_post runtime receiver owned_ref lookup unsupported invoke op p o w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_number_wrapper op client api :
    fntbl_entry client (number_client op api) -∗
    number_spec runtime receiver owned_ref lookup unsupported invoke op api -∗
    number_spec runtime receiver owned_ref lookup unsupported invoke op client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p o w) "Ho Hw".
    by iApply (wp_number_client with "Hfn Hapi Ho Hw").
  Qed.

  Lemma wp_negate_positive release client pos neg drop p x w :
    fntbl_entry client (impl_client_negate_positive neg pos drop) -∗
    number_spec runtime receiver owned_ref lookup unsupported invoke Positive pos -∗
    number_spec runtime receiver owned_ref lookup unsupported invoke Negative neg -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned_ref
      (Runtime.Effects.chain (slot_call (lookup Positive) (unsupported Positive) invoke x)
        (λ y, cleanup release y (slot_call (lookup Negative) (unsupported Negative) invoke y)) w) v }}.
  Proof.
    rewrite !number_spec_equiv.
    exact (wp_unary_temporary runtime receiver owned_ref release
      (slot_call (lookup Positive) (unsupported Positive) invoke)
      (slot_call (lookup Negative) (unsupported Negative) invoke)
      client pos neg drop p x w).
  Qed.

  Variable hash_slot : World -> Object -> option Slot.
  Variable unhashable : Object -> World -> Exception -> World -> Prop.
  Variable hash_invoke : Slot -> Object -> World ->
    api_result (hash_value (max_int ssize_t)) Exception -> World -> Prop.

  Lemma wp_hash_client client api p o w :
    fntbl_entry client (impl_client_hash api) -∗
    hash_spec runtime receiver hash_slot unhashable hash_invoke api -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ hash_post runtime receiver hash_slot unhashable hash_invoke p o w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_unhashable_client client api p o w :
    fntbl_entry client (impl_client_unhashable api) -∗
    hash_not_implemented_spec runtime receiver unhashable api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ unhashable_post runtime receiver unhashable p o w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.
End Clients.
