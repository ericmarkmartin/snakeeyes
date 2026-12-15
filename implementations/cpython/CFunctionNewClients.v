From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef CFunctions.
From SnakeEyes.Iris Require Import CFunctions.
From SnakeEyes.CAPI Require Import CFunctions.
From SnakeEyes.CPython Require Import CFunctionNewCode CFunctionFrame CFunctionWrappers CFunctionNew.
From SnakeEyes.Examples.CFunctions Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver edge owned : loc -> O -> iProp Σ.
  Variable untracked tracked : W -> convention -> loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Local Notation make := (create_api m runtime receiver owned N address code).

  Definition constructor_link e api : iProp Σ :=
    (fntbl_entry api (method_body e) ∗
      constructor_dependencies m runtime receiver edge untracked tracked e ∗
      publish_builtin m runtime edge tracked N address code owned e)%I.

  Lemma wp_constructor e api :
    constructor_link e api -∗ make WithClass api.
  Proof.
    iIntros "(Hapi & Hdeps & Hpublish)".
    by iApply (wp_PyCMethod_New with "Hapi Hdeps Hpublish").
  Qed.

  Theorem wp_new_client e client basic extended api :
    fntbl_entry client (impl_client_new basic) -∗
    fntbl_entry basic (impl_PyCFunction_New extended) -∗
    fntbl_entry extended (impl_PyCFunction_NewEx api) -∗
    constructor_link e api -∗ make Basic client.
  Proof.
    iIntros "Hclient Hbasic Hextended Hlink". iApply (wp_new with "Hclient").
    iApply (wp_PyCFunction_New with "Hbasic"). iApply (wp_PyCFunction_NewEx with "Hextended").
    by iApply (wp_constructor with "Hlink").
  Qed.

  Theorem wp_extended_client e client extended api :
    fntbl_entry client (impl_client_extended extended) -∗
    fntbl_entry extended (impl_PyCFunction_NewEx api) -∗
    constructor_link e api -∗ make WithModule client.
  Proof.
    iIntros "Hclient Hextended Hlink". iApply (wp_extended with "Hclient").
    iApply (wp_PyCFunction_NewEx with "Hextended"). by iApply (wp_constructor with "Hlink").
  Qed.

  Theorem wp_method_client e client api :
    fntbl_entry client (impl_client_method api) -∗ constructor_link e api -∗ make WithClass client.
  Proof.
    iIntros "Hclient Hlink". iApply (wp_method with "Hclient"). by iApply (wp_constructor with "Hlink").
  Qed.

  Theorem wp_macro_client e client api :
    fntbl_entry client (impl_client_macro api) -∗ constructor_link e api -∗ make Basic client.
  Proof.
    iIntros "Hclient Hlink". iApply (wp_macro with "Hclient"). by iApply (wp_constructor with "Hlink").
  Qed.

  Theorem wp_macro_ex_client e client api :
    fntbl_entry client (impl_client_macro_ex api) -∗
    constructor_link e api -∗ make WithModule client.
  Proof.
    iIntros "Hclient Hlink". iApply (wp_macro_ex with "Hclient"). by iApply (wp_constructor with "Hlink").
  Qed.
End Clients.
