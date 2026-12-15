From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From SnakeEyes.Runtime Require Import MethodDef ModuleFunctions.
From SnakeEyes.CAPI Require Import Binary MethodDef Exception StatusCapture ModuleFunctions.
From SnakeEyes.Examples.ModuleFunctions Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O D Fn E : Type}.
  Variable m : method_model W O D Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable owned_error : loc -> E -> iProp Σ.
  Let add := add_api m runtime receiver N address code.

  Lemma wp_add client api :
    fntbl_entry client (impl_client_add api) -∗ add api -∗ add client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x ds w) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_error client api take p q x ds w :
    fntbl_entry client (impl_client_error take api) -∗
    add api -∗ get_raised_spec runtime owned_error take -∗
    receiver p x -∗ table N address code q ds -∗ runtime w None -∗
    WP call_pair client p q
      {{ error_post m runtime receiver N address code owned_error p q x ds w }}.
  Proof.
    iIntros "Hfn Hapi Htake Hp Hq Hw".
    iApply (wp_capture_pair _ api take with "Hfn").
    iApply (wp_error_calls with "Hapi Htake Hp Hq Hw").
  Qed.
End Clients.
