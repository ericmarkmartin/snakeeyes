From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Integral.
From SnakeEyes.CAPI Require Import Unary Binary Integral.
From SnakeEyes.Examples.Integral Require Import Code.

Definition narrow_client op :=
  match op with
  | AsInt => impl_client_as_int
  | AsLong => impl_client_as_long
  | AsLongLong => impl_client_as_ll
  | AsSize => impl_client_as_size
  | AsUnsignedLong => impl_client_as_ulong
  | AsUnsignedLongLong => impl_client_as_ull
  | AsUnsignedLongMask => impl_client_ulong_mask
  | AsUnsignedLongLongMask => impl_client_ull_mask
  end.

Definition construct_client op :=
  match op with
  | FromLong => impl_client_from_long
  | FromLongLong => impl_client_from_ll
  | FromSsize => impl_client_from_ssize
  | FromUnsignedLong => impl_client_from_ulong
  | FromUnsignedLongLong => impl_client_from_ull
  | FromSize => impl_client_from_size
  | BoolFromLong => impl_client_from_bool
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : integral_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Lemma wp_narrow_client op client api p obj w :
    fntbl_entry client (narrow_client op api) -∗ narrow_spec model runtime receiver op api -∗
    receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ narrow_post model runtime receiver op p obj w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_overflow_client (wide : bool) client api p slot obj w :
    fntbl_entry client ((if wide then impl_client_ll_overflow else impl_client_long_overflow) api) -∗
    overflow_spec model runtime receiver api -∗
    receiver p obj -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
    WP call_pair client p slot {{ overflow_post model runtime receiver p slot obj w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hslot Hw".
    destruct wide; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hslot Hw").
  Qed.

  Lemma wp_construct_client op client api value n w :
    val_to_Z value (source_type op) = Some n ->
    fntbl_entry client (construct_client op api) -∗ construct_spec model runtime owned_ref op api -∗
    runtime w None -∗ WP Call (Val client) [Val value] {{ construct_post model runtime owned_ref op n w }}.
  Proof.
    iIntros (Hv) "Hfn #Hapi Hw".
    have Hbody : construct_client op api = scalar_forwarder (source_type op) api by destruct op; done.
    rewrite Hbody. iApply (wp_forward_scalar _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" with "[] Hw"). done.
  Qed.
End Clients.
