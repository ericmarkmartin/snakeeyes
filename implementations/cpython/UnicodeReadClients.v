From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text.
From SnakeEyes.CAPI Require Import Indexed Text.
From SnakeEyes.CPython Require Import UnicodeReadFrame UnicodeReadBounds
  UnicodeReadHit UnicodeReadAccess UnicodeReadApi.
From SnakeEyes.Examples.Text Require Import Code.
Require SnakeEyes.Examples.Text.Proof.

Section Clients.
  Context `{!refinedcG Σ}.

  (* A concrete success needs no diagnostic entries. Neither a setter
     nor a runtime-wide quantified contract occurs in this statement. *)
  Theorem wp_client_read_row e links client api p iv i s path width c :
    val_to_Z iv i64 = Some i -> at_index s i = Some c ->
    fntbl_entry client (impl_client_read api) -∗
    fntbl_entry api (char_read_body e) -∗ char_checks e -∗
    char_entries e links path -∗ char_row p path width s -∗
    WP call_index client p iv {{ v, ⌜val_to_Z v u32 = Some c⌝ ∗ char_row p path width s }}.
  Proof.
    iIntros (Hi Hhit) "Hclient Hfn Hchecks Hentries Hrow".
    iApply (wp_forward_index _ _ _ _ i with "Hclient"); first done.
    iPoseProof (char_row_access _ _ _ _ _ _ i with "Hentries Hrow") as "Haccess".
    iApply (wp_PyUnicode_ReadChar _ _ _ _ _ _ _ _ _ Hi with "Hfn Hchecks Haccess").
    rewrite /char_result Hhit. iIntros (v Hv) "Hrow". by iFrame.
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_client_read_api e links client api :
    fntbl_entry client (impl_client_read api) -∗ fntbl_entry api (char_read_body e) -∗
    char_checks e -∗ char_rows model runtime receiver e links -∗
    char_errors model runtime e -∗ read_spec model runtime receiver client.
  Proof.
    iIntros "Hclient Hapi Hchecks Hrows Herr".
    iApply (Examples.Text.Proof.wp_read with "Hclient").
    iApply (wp_read_char_api _ _ _ _ links with "Hapi Hchecks [Hrows] Herr").
    by iApply char_row_loans.
  Qed.
End Clients.
