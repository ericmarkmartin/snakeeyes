From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Modules ImportCache RelativeNames ImportLevel ImportHooks.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Reference WithTemporary ImportHooks.
From SnakeEyes.Examples.ImportHooks Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W A O P E : Type}.
  Variable m : hooks W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Let drop := release_value (module_ops (registry (resolution (engine m)))).

  Lemma wp_import client api :
    fntbl_entry client (impl_client_import api) -∗
    import_api m runtime receiver owned api -∗ import_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p key w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_import_bytes client api :
    fntbl_entry client (impl_client_import_bytes api) -∗
    bytes_api m runtime owned api -∗ bytes_api m runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p key w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_no_block client api :
    fntbl_entry client (impl_client_no_block api) -∗
    no_block_api m runtime owned api -∗ no_block_api m runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p key w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_reload client api :
    fntbl_entry client (impl_client_reload api) -∗
    reload_api m runtime receiver owned api -∗ reload_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p key w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_import_reload client make invoke dec p key w :
    fntbl_entry client (impl_client_import_reload make invoke dec) -∗
    import_api m runtime receiver owned make -∗ reload_api m runtime receiver owned invoke -∗
    decref_spec runtime owned drop dec -∗ object_loan receiver owned wp_if_precond -∗
    receiver p key -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p key ∗
      object_post runtime owned (import_reload m key w) v }}.
  Proof.
    iIntros "Hfn Hmake Hinvoke Hdrop Hloan Hp Hw".
    iApply (wp_unary_temporary runtime receiver owned drop (import_key_object m)
      (reload m) client make invoke dec p key w with "Hfn Hmake Hinvoke Hdrop Hloan Hp Hw").
  Qed.
End Clients.
