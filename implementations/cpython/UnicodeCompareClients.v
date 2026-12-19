From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Text Binary.
From SnakeEyes.CPython Require Import UnicodeTypeLoan UnicodeCompareStorage UnicodeCompareApi.
From SnakeEyes.Examples.Text Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.

  Theorem wp_client_compare_self client api f p (R : iProp Σ) :
    fntbl_entry client (impl_client_compare api) -∗ uo_api_table api f -∗
    unicode_type_loan p R -∗ R -∗
    WP call_pair client p p {{ v, ⌜v = i2v 0 i32⌝ ∗ R }}.
  Proof.
    iIntros "Hclient Htable Hloan HR". iApply (wp_forward_pair with "Hclient").
    by iApply (wp_compare_self with "Htable Hloan HR").
  Qed.

  Theorem wp_client_compare_storage client api f e links p q s t (R P : iProp Σ) :
    fntbl_entry client (impl_client_compare api) -∗
    uo_program api f e -∗ uo_libraries e -∗ uo_operands e links p q s t R P -∗ R -∗ P -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (compare_text s t)⌝ ∗ R ∗ P }}.
  Proof.
    iIntros "Hclient Hprog Hlib Hops HR HP". iApply (wp_forward_pair with "Hclient").
    by iApply (wp_compare_storage with "Hprog Hlib Hops HR HP").
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Theorem wp_client_compare client api f e links :
    fntbl_entry client (impl_client_compare api) -∗
    uo_program api f e -∗ uo_libraries e -∗ uo_inputs model runtime receiver e links -∗
    text_binary_spec model runtime receiver owned_ref CompareText client.
  Proof.
    iIntros "Hclient Hapi Hlib Hinputs".
    iApply (wp_two_strings _ _ _ _ CompareText _ _ with "Hclient").
    by iApply (wp_compare_api with "Hapi Hlib Hinputs").
  Qed.
End Clients.
