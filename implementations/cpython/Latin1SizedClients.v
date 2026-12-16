From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Memory.
From SnakeEyes.CAPI Require Import Binary StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeUnit UnicodeData
  UTF8ViewFrame UTF8ViewEnsure UTF8ViewExport UTF8ViewSlot UTF8ViewApi
  UTF8FillFrame UTF8FillRows UTF8FillKnown UTF8FillClients UTF8FillResult UTF8Fill
  BytesWriter BytesResizeStorage Latin1Bytes Latin1Frame Latin1Size Latin1Clients Latin1Sized.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ve : view_env.
  Variable e : fill_env.
  Variable w : writer_env.
  Variable links : data_links.
  Variable h : loc.
  Variable path : unicode_path.
  Variable q : Qp.
  Variable data : list byte.
  Variable Err R : iProp Σ.
  Let n := Z.of_nat (length data).
  Local Notation src := (latin_source h path q data).
  Local Notation cold := (cache_record h path ByteWidth n NULL_loc 0).

  (* Growth can fail while obtaining the temporary bytes object.
     On success R is available again after its decref. Only then
     can the cache writer need its own NoMemory call. *)
  Definition latin_sized_services :=
    (fntbl_entry (ve_fill ve) (fill_body e) ∗ fill_accessors e links path ∗
      fill_services token e ∗ latin_entries e w ∗
      writer_services e w (latin_reservation data) Err R ∗
      (R -∗ WP Call (Val (fe_nomem e)) [] {{ _, Err }}))%I.

  Lemma latin_sized_cold :
    n ≤ latin_limit ->
    latin_sized_services -∗ src -∗
    cold_services token ve e links h path ByteWidth n (latin_utf8 data) (src ∗ Err) (src ∗ R).
  Proof.
    iIntros (Hn) "($ & $ & $ & [Hfn Hentries] & Hstorage & Hnomem) Hsrc".
    iSplitR "Hnomem"; last first.
    { iIntros "[Hsrc HR]". iApply (wp_wand with "(Hnomem HR)"). by iIntros (v) "$". }
    iIntros (wr nv Hv) "Hslot".
    iPoseProof (wp_ucs1lib_utf8_sized _ _ _ h _ _ _ data _ _ Hv Hn with
      "Hfn Hentries Hsrc Hslot Hstorage") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hsrc [Hfail|Hok]]".
    - iLeft. iDestruct "Hfail" as "[$ Hdrop]".
      iApply (wp_wand with "Hdrop"). by iIntros (r) "[$ $]".
    - iRight. iDestruct "Hok" as (route ->) "[$ Hdrop]".
      iSplit; first done.
      iIntros "Hpayload". iApply (wp_wand with "(Hdrop Hpayload)"). by iIntros (r) "[$ $]".
  Qed.

  Definition latin_sized_followup client slot old :=
    latin_delivery token h path q data Err (src ∗ R) client slot old.

  Theorem wp_client_latin_sized_repeat client api slot old :
    path ≠ CompactData true -> n ≤ latin_limit ->
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    latin_sized_services -∗ view_receiver h true -∗ cold -∗ src -∗ size_out slot old None -∗
    latin_sized_followup client slot old.
  Proof.
    iIntros (Hpath Hn) "Hclient Hapi Hservices Htype Hcold Hsrc Hslot".
    iPoseProof (latin_sized_cold Hn with "Hservices Hsrc") as "Hfill".
    by iApply (wp_latin_delivery token ve e links h path q data Err _ client api slot old
      Hpath (latin_output_room _ Hn) with "Hclient Hapi Hfill Htype Hcold Hslot").
  Qed.
End Clients.
