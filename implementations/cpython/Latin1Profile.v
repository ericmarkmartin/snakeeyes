From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Memory StringBuffers.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeData UTF8ViewFrame UTF8FillFrame
  UTF8FillKnown UTF8FillRows UTF8FillResult UTF8FillProfile UTF8Fill UTF8FillApi
  BytesWriter Latin1Bytes Latin1Clients.

Local Open Scope Z_scope.

Section Profile.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ve : view_env.
  Variable e : fill_env.
  Variable h : loc.
  Variable x : O.
  Variable w : W.
  Let tm := strings (codecs model).

  (* With no old cache, the physical one-byte source determines the
     encoding, independently of the current error handler. *)
  Lemma latin_writer env path q data :
    utf8_cache tm w x = None -> (length data ≤ 256)%nat ->
    latin_entries e env -∗ cache_record h path ByteWidth (character_count (latin_text data)) NULL_loc 0 -∗
    latin_source h path q data -∗
    (latin_source h path q data -∗ writer_effect model runtime receiver token e h path
      ByteWidth x w (latin_text data) (latin_utf8 data)) -∗
    writer_call model runtime receiver token e h path ByteWidth x w (latin_text data).
  Proof.
    iIntros (Hcache Hn) "Hentries [Hheader Hcache] Hsrc Heffect".
    set R := writer_publication model runtime receiver token e h path ByteWidth x w
      (latin_text data) (latin_utf8 data).
    set Err := writer_failure model runtime receiver h x w (latin_text data).
    iPoseProof (encode_latin _ _ _ _ _ _ Err R Hn with
      "Hentries Hsrc [Hheader Heffect]") as "Hencoder".
    { iIntros "Hsrc". rewrite /R /writer_publication. iFrame "Hheader". iSplitR.
      - iPureIntro. rewrite /encode_relation Hcache. intros _. by apply latin_encoding.
      - by iApply "Heffect". }
    iIntros (wr nv Hv) "Hslot". change (val_to_Z nv i64 = Some (character_count (latin_text data))) in Hv.
    rewrite latin_text_count in Hv.
    iApply (wp_wand with "(Hencoder [//] Hslot)"). iIntros (v) "[Hfail|Hdone]".
    - by iLeft.
    - iDestruct "Hdone" as (route ->) "[Hpayload Hdrop]".
      iRight. iExists route, (latin_utf8 data). iFrame.
      iPureIntro. split; first done. by apply latin_cache_size.
  Qed.

  Definition latin_input s :=
    (∃ env links path q data,
      ⌜path ≠ CompactData true ∧ (length data ≤ 256)%nat ∧ s = latin_text data⌝ ∗
      fntbl_entry (ve_fill ve) (fill_body e) ∗ fill_accessors e links path ∗
      fill_services token e ∗ latin_entries e env ∗
      cache_record h path ByteWidth (character_count s) NULL_loc 0 ∗
      latin_source h path q data ∗
      (latin_source h path q data -∗ writer_effect model runtime receiver token e h path
        ByteWidth x w s (latin_utf8 data)))%I.

  Lemma latin_to_fill s :
    utf8_cache tm w x = None -> latin_input s -∗ fill_input model runtime receiver token ve e h x w s.
  Proof.
    iIntros (Hcache) "(%env & %links & %path & %q & %data & %Hrow & Hfn & Haccess &
      Hservices & Hentries & Hrow & Hsrc & Heffect)".
    destruct Hrow as [Hpath [Hn ->]].
    iExists links, path, ByteWidth. iFrame "Hfn Haccess Hservices Hrow". iSplit; first done.
    iIntros "Hrow". by iApply (latin_writer _ _ _ _ Hcache Hn with "Hentries Hrow Hsrc Heffect").
  Qed.
End Profile.
