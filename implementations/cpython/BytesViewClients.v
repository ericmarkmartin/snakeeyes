From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringBuffers.
From SnakeEyes.CAPI Require Import StringBuffers.
From SnakeEyes.CPython Require Import BytesViewFrame BytesViewProtocol BytesViewApi.
From SnakeEyes.Examples.StringBuffers Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_client_bytes client api e :
    fntbl_entry client (impl_client_bytes api) -∗
    fntbl_entry api (bytes_pointer_body e) -∗ bytes_members e -∗
    bytes_protocol model runtime receiver e AddressOnly -∗
    bytes_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hfn Hmembers Hopen". iApply (wp_bytes with "Hclient").
    by iApply (wp_bytes_view with "Hfn Hmembers Hopen").
  Qed.

  Theorem wp_client_bytes_size client api e :
    fntbl_entry client (impl_client_bytes_size api) -∗
    bytes_status_entries api e -∗ bytes_output_error model runtime receiver e -∗
    bytes_protocol model runtime receiver e WithLength -∗
    bytes_protocol model runtime receiver e CheckNUL -∗
    bytes_size_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hentries Hbad Hlength Hnul". iApply (wp_bytes_size with "Hclient").
    by iApply (wp_bytes_view_size with "Hentries Hbad Hlength Hnul").
  Qed.
End Clients.
