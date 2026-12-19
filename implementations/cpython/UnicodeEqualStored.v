From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Binary Binding Text StoredText.
From SnakeEyes.CPython Require Import UnicodeEqual UnicodeEqualClients UnicodeEqualApi.
From SnakeEyes.Examples.Text Require Import Code Stored.
Require SnakeEyes.Iris.StoredText.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_client_equal_size_stored mode client api e views data :
    fntbl_entry client (impl_client_equal_size api) -∗
    ue_models api e -∗ ue_readers e -∗ ue_inputs model runtime receiver mode e views data -∗
    stored_sized_spec model runtime receiver mode client.
  Proof.
    iIntros "Hclient Hmodels Hread Hinputs". iApply (wp_stored_size with "Hclient").
    by iApply (ue_sized_stored with "Hmodels Hread Hinputs").
  Qed.

  Theorem wp_client_equal_size_canonical client api e views data :
    fntbl_entry client (impl_client_equal_size api) -∗
    ue_models api e -∗ ue_readers e -∗
    ue_inputs model runtime receiver (canonical_mode model) e views data -∗
    sized_spec model runtime receiver client.
  Proof.
    rewrite -stored_sized_canonical. apply wp_client_equal_size_stored.
  Qed.

  Theorem wp_client_equal_utf8_stored mode client api sized strlen e views data :
    fntbl_entry client (impl_client_equal_utf8 api) -∗ ue_wrapped api sized strlen -∗
    ue_models sized e -∗ ue_readers e -∗ ue_inputs model runtime receiver mode e views data -∗
    ue_terminated_spec model runtime receiver mode client.
  Proof.
    iIntros "#Hclient #Hwrap #Hmodels #Hread #Hinputs".
    iPoseProof (ue_terminated_stored with "Hwrap Hmodels Hread Hinputs") as "#Hapi".
    iIntros "!>" (p q x s bytes w Hbytes) "Hp Hq Hw". iApply (wp_forward_pair with "Hclient").
    by iApply ("Hapi" $! p q x s bytes w with "[] Hp Hq Hw").
  Qed.

  Theorem wp_client_equal_utf8_canonical client api sized strlen e views data :
    fntbl_entry client (impl_client_equal_utf8 api) -∗ ue_wrapped api sized strlen -∗
    ue_models sized e -∗ ue_readers e -∗
    ue_inputs model runtime receiver (canonical_mode model) e views data -∗
    Iris.Text.bytes_spec model runtime receiver ue_cstring false
      (caesium_binding (pair_expr client) integer_value).
  Proof.
    rewrite -Iris.StoredText.stored_bytes_canonical. apply wp_client_equal_utf8_stored.
  Qed.
End Clients.
