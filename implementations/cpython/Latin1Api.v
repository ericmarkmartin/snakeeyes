From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs Memory StringBuffers.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import UTF8ViewFrame UTF8ViewApi UTF8ViewSource
  UTF8FillFrame UTF8FillApi UTF8EncoderApi Latin1Profile.
From SnakeEyes.Examples.StringBuffers Require Import Code Proof.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ve : view_env.
  Variable e : fill_env.
  Let tm := strings (codecs model).

  (* Only uncached values entering unicode_fill_utf8 are restricted
     to the bounded Latin-1 domain. Other values retain their original
     metadata or diagnostic obligations. *)
  Local Notation input := (latin_input model runtime receiver token ve e).
  Definition latin_case_input p x w := encoder_case model runtime receiver ve input p x w.
  Definition latin_protocol := encoder_protocol model runtime receiver ve input.

  Lemma latin_fill_protocol :
    latin_protocol -∗ fill_protocol model runtime receiver token ve e.
  Proof.
    apply encoder_fill. intros p x w s Hcache. by apply latin_to_fill.
  Qed.

  Theorem wp_client_utf8_latin client api :
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    latin_protocol -∗ utf8_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hentries Hprotocol".
    iPoseProof (latin_fill_protocol with "Hprotocol") as "Hfill".
    by iApply (wp_client_utf8_fill with "Hclient Hentries Hfill").
  Qed.

  Theorem wp_client_utf8_size_latin client api p x w :
    fntbl_entry client (impl_client_utf8_size api) -∗ view_api_entries api ve -∗
    latin_protocol -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ size_post model runtime receiver p x w }}.
  Proof.
    iIntros "Hclient Hentries Hprotocol Hp Hw".
    iPoseProof (latin_fill_protocol with "Hprotocol") as "Hfill".
    by iApply (wp_client_utf8_size_fill with "Hclient Hentries Hfill Hp Hw").
  Qed.
End API.
