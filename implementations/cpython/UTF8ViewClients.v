From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Binary StringBuffers Forward.
From SnakeEyes.CPython Require Import UTF8ViewApi UTF8ViewSource UTF8ViewSlot
  UTF8ViewExport UTF8ViewFrame UTF8ViewWarm.
From SnakeEyes.Examples.StringBuffers Require Import Code Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_client_utf8 client api e :
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api e -∗
    view_protocol model runtime receiver e -∗ utf8_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hentries Hprotocol". iApply (wp_utf8 with "Hclient").
    by iApply (wp_PyUnicode_AsUTF8AndSize with "Hentries Hprotocol").
  Qed.

  Theorem wp_client_utf8_size client api e p x w :
    fntbl_entry client (impl_client_utf8_size api) -∗ view_api_entries api e -∗
    view_protocol model runtime receiver e -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ size_post model runtime receiver p x w }}.
  Proof.
    iIntros "Hclient Hentries Hprotocol Hp Hw". iApply (wp_utf8_size with "Hclient [Hentries Hprotocol] Hp Hw").
    by iApply (wp_PyUnicode_AsUTF8AndSize with "Hentries Hprotocol").
  Qed.
End Clients.

Section Direct.
  Context `{!refinedcG Σ}.

  (* A one-shot linked call from a physical view, independent of any
     assumptions about other objects, cache misses or exceptions. *)
  Theorem wp_client_utf8_hot client api e p q old k data R :
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api e -∗
    view_receiver p true -∗ view_kept p k data R -∗ size_out q old None -∗
    WP call_pair client p q {{ v,
      view_receiver p true ∗ view_written q old (character_count data) ∗ read_loan k data v R }}.
  Proof.
    iIntros "Hclient (Hfn & Hchecks & #Hrouter) Htype Hkept Hslot".
    iApply (wp_forward [("receiver", PtrOp); ("length", PtrOp)]
      client api [val_of_loc p; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iDestruct "Hrouter" as "[#Hentries #Hensure]".
    iPoseProof (wp_view_export _ _ _ _ _ true
      (λ result n, (⌜n = character_count data⌝ ∗ view_receiver p true ∗
        read_loan k data (val_of_loc result) R)%I)
      with "Hfn Hchecks Hentries Htype Hslot [Hkept]") as "Hcall".
    { iIntros "Htype". iApply (wp_view_hot with "[$Hentries $Hensure] Hkept").
      iIntros "Hloan". by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "(%result & %n & -> & Hwritten & -> & $ & $)".
    done.
  Qed.
End Direct.
