From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Memory.
From SnakeEyes.CAPI Require Import Binary StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeUnit UnicodeData
  UTF8ViewFrame UTF8ViewEnsure UTF8ViewExport UTF8ViewSlot UTF8ViewApi
  UTF8FillFrame UTF8FillRows UTF8FillKnown UTF8FillClients UTF8FillResult UTF8Fill
  BytesWriter Latin1Bytes Latin1Frame Latin1Encoder.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Definition latin_text (data : list byte) := byte_val <$> data.

Lemma latin_cache_size data :
  (length data ≤ 256)%nat -> Z.of_nat (length (latin_utf8 data)) < max_int i64.
Proof.
  intros Hn. have Hlen := latin_length data.
  change (Z.of_nat (length (latin_utf8 data)) < 9223372036854775807). lia.
Qed.

Lemma latin_text_count data : character_count (latin_text data) = Z.of_nat (length data).
Proof. by rewrite /character_count /latin_text length_fmap. Qed.

Section Input.
  Context `{!refinedcG Σ}.

  Definition latin_source h path q data := (data_pointer h path ↦{q} scan_bytes data)%I.

  Definition latin_entries e w :=
    (fntbl_entry (fe_encode1 e) (latin_body e w) ∗ writer_entries e w)%I.

  Lemma encode_latin e w h path q data (Err R : iProp Σ) :
    (length data ≤ 256)%nat ->
    latin_entries e w -∗ latin_source h path q data -∗
    (latin_source h path q data -∗ R) -∗
    encode_known e h path ByteWidth (Z.of_nat (length data)) (latin_utf8 data) Err R.
  Proof.
    iIntros (Hn) "[Hfn Hentries] Hsrc Hrestore". iIntros (wr nv Hv) "Hslot".
    iPoseProof (wp_ucs1lib_utf8_small _ _ _ h _ _ _ _ Hv Hn with
      "Hfn Hentries Hsrc Hslot") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hsrc & _ & Hresult)".
    by iApply ("Hresult" with "(Hrestore Hsrc)").
  Qed.
End Input.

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
  Variable Err : iProp Σ.
  Let n := Z.of_nat (length data).
  Local Notation src := (latin_source h path q data).
  Local Notation cold := (cache_record h path ByteWidth n NULL_loc 0).
  Local Notation stored k := (published_cache token h path ByteWidth n k (latin_utf8 data)).

  Definition latin_services :=
    (fntbl_entry (ve_fill ve) (fill_body e) ∗ fill_accessors e links path ∗
      fill_services token e ∗ latin_entries e w ∗ WP Call (Val (fe_nomem e)) [] {{ _, Err }})%I.

  Lemma latin_cold :
    (length data ≤ 256)%nat ->
    latin_services -∗ src -∗
    cold_services token ve e links h path ByteWidth n (latin_utf8 data) (src ∗ Err) src.
  Proof.
    iIntros (Hn) "($ & $ & $ & Hentries & Hnomem) Hsrc". iSplitR "Hnomem".
    - iApply (encode_latin _ _ _ _ _ _ _ _ Hn with "Hentries Hsrc"). by iIntros "$".
    - iIntros "Hsrc". iApply (wp_wand with "Hnomem"). by iIntros (v) "$".
  Qed.

  Definition latin_delivery (restore : iProp Σ) client slot old :=
    (WP call_pair client h slot {{ v,
      (⌜v = val_of_loc NULL_loc⌝ ∗ view_written slot old (-1) ∗ view_receiver h true ∗ cold ∗ src ∗ Err) ∨
      (∃ k, ⌜v = val_of_loc k⌝ ∗ view_written slot old (character_count (flat_map utf8_char (latin_text data))) ∗
        WP call_pair client h NULL_loc {{ r, ⌜r = v⌝ ∗ view_receiver h true ∗
          read_loan k (flat_map utf8_char (latin_text data)) r (stored k ∗ restore) }}) }})%I.

  Definition latin_followup client slot old := latin_delivery src client slot old.

  Lemma wp_latin_delivery restore client api slot old :
    path ≠ CompactData true -> Z.of_nat (length (latin_utf8 data)) < max_int i64 ->
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    cold_services token ve e links h path ByteWidth n (latin_utf8 data) (src ∗ Err) restore -∗
    view_receiver h true -∗ cold -∗ size_out slot old None -∗
    latin_delivery restore client slot old.
  Proof.
    iIntros (Hpath Hn) "Hclient Hapi Hfill Htype Hcold Hslot".
    have Hencode := proj2 (latin_encoding data).
    rewrite /latin_delivery /latin_text -Hencode /character_count length_fmap.
    by iApply (wp_client_utf8_cold_repeat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hpath Hn with "Hclient Hapi Hfill Htype Hcold Hslot").
  Qed.

  (* The only allocation that can fail in this specialization is
     the separately allocated UTF-8 cache. On success the second
     generated client call borrows the identical pointer. *)
  Theorem wp_client_latin_repeat client api slot old :
    path ≠ CompactData true -> (length data ≤ 256)%nat ->
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    latin_services -∗ view_receiver h true -∗ cold -∗ src -∗ size_out slot old None -∗
    latin_followup client slot old.
  Proof.
    iIntros (Hpath Hn) "Hclient Hapi Hservices Htype Hcold Hsrc Hslot".
    iPoseProof (latin_cold Hn with "Hservices Hsrc") as "Hfill".
    by iApply (wp_latin_delivery src client api slot old
      Hpath (latin_cache_size _ Hn) with "Hclient Hapi Hfill Htype Hcold Hslot").
  Qed.
End Clients.
