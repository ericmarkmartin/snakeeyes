From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs StringBuffers.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import ByteArrayViewApi.
From SnakeEyes.Examples.StringBuffers Require Import Code Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver exclusive : loc -> O -> iProp Σ.

  Theorem wp_client_array client api get empty size :
    fntbl_entry client (impl_client_array api) -∗ bytearray_entries api get empty size -∗
    bytearray_reader model runtime receiver empty -∗ array_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hentries Hopen". iApply (wp_array with "Hclient").
    by iApply (wp_PyByteArray_AsString with "Hentries Hopen").
  Qed.

  Theorem wp_client_mutable_array client api get empty size :
    fntbl_entry client (impl_client_array api) -∗ bytearray_entries api get empty size -∗
    bytearray_writer model runtime exclusive empty -∗ mutable_api model runtime exclusive client.
  Proof.
    iIntros "Hclient Hentries Hopen". iApply (wp_mutable_array with "Hclient").
    by iApply (wp_PyByteArray_AsString_mutable with "Hentries Hopen").
  Qed.

  Theorem wp_client_first client api get empty size p x data w err :
    buffer (codecs model) ByteArray w x = Some data ->
    fntbl_entry client (impl_client_first api) -∗ bytearray_entries api get empty size -∗
    bytearray_reader model runtime receiver empty -∗ receiver p x -∗ runtime w err -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v u8 = Some (hd 0 data)⌝ ∗ receiver p x ∗ runtime w err }}.
  Proof.
    iIntros (Hdata) "Hclient Hentries Hopen Hp Hw".
    iApply (wp_first _ _ _ _ _ _ _ _ _ _ Hdata with "Hclient [Hentries Hopen] Hp Hw").
    by iApply (wp_PyByteArray_AsString with "Hentries Hopen").
  Qed.

  Theorem wp_client_zero_first client api get empty size p x c data w err :
    buffer (codecs model) ByteArray w x = Some (c :: data) ->
    fntbl_entry client (impl_client_zero_first api) -∗ bytearray_entries api get empty size -∗
    bytearray_writer model runtime exclusive empty -∗ exclusive p x -∗ runtime w err -∗
    WP call_ptr client p {{ _, exclusive p x ∗ ∃ after, runtime after err ∗
      ⌜buffer (codecs model) ByteArray after x = Some (0 :: data)⌝ }}.
  Proof.
    iIntros (Hdata) "Hclient Hentries Hopen Hp Hw".
    iApply (wp_zero_first _ _ _ _ _ _ _ _ _ _ _ Hdata with "Hclient [Hentries Hopen] Hp Hw").
    by iApply (wp_PyByteArray_AsString_mutable with "Hentries Hopen").
  Qed.
End Clients.
