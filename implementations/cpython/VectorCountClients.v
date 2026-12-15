From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import VectorArguments.
From SnakeEyes.CAPI Require Import VectorArray VectorCall VectorCount.
From SnakeEyes.Examples.VectorCall Require Import Code Proof.
From SnakeEyes.CPython Require Import VectorCountCode VectorCount.

Section Count.
  Context `{!refinedcG Σ}.

  Theorem wp_linked_nargs client api helper :
    fntbl_entry client (impl_client_nargs api) -∗
    fntbl_entry api (impl_PyVectorcall_NARGS helper) -∗
    fntbl_entry helper impl__PyVectorcall_NARGS -∗ nargs_api client.
  Proof.
    iIntros "Hfn Hapi Hhelper". iApply (wp_nargs with "Hfn").
    iApply (wp_PyVectorcall_NARGS with "Hapi Hhelper").
  Qed.

  (* A method frame counts the receiver, even when it is also available
     as scratch. Flat keyword values are excluded from either count. *)
  Corollary wp_linked_frame_count {Id : Type} (receiver : loc -> Id -> iProp Σ)
      (address : Id -> loc) client api helper kind fr names a :
    fntbl_entry client (impl_client_nargs api) -∗
    fntbl_entry api (impl_PyVectorcall_NARGS helper) -∗
    fntbl_entry helper impl__PyVectorcall_NARGS -∗
    arguments receiver address kind fr names a -∗
    WP Call (Val client) [Val (nargsf fr)] {{ r,
      ⌜val_to_Z r ssize_t = Some (Z.of_nat (positional_count a))⌝ ∗
      arguments receiver address kind fr names a }}.
  Proof.
    iIntros "Hfn Hapi Hhelper Hargs".
    iApply (wp_count_parameters with "[Hfn Hapi Hhelper] Hargs").
    iApply (wp_linked_nargs with "Hfn Hapi Hhelper").
  Qed.
End Count.
