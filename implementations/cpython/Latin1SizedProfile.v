From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Memory StringBuffers.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeData UTF8ViewFrame UTF8FillFrame
  UTF8FillKnown UTF8FillRows UTF8FillResult UTF8FillProfile UTF8Fill UTF8FillApi
  BytesWriter BytesResizeStorage Latin1Bytes Latin1Frame Latin1Size Latin1Clients Latin1Sized.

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


  (* Source bytes and metadata stay framed across temporary object
     allocation and release. A failed reservation returns them to
     the runtime with its pending exception. On success the runtime
     commits publication or handles cache allocation failure. *)
  Definition latin_sized_actions env path q data :=
    writer_services e env (latin_reservation data)
      (cache_record h path ByteWidth (character_count (latin_text data)) NULL_loc 0 -∗
       latin_source h path q data -∗
       writer_failure model runtime receiver h x w (latin_text data))
      (latin_source h path q data -∗ writer_effect model runtime receiver token e h path
        ByteWidth x w (latin_text data) (latin_utf8 data)).

  Lemma latin_writer_sized env path q data :
    utf8_cache tm w x = None -> Z.of_nat (length data) ≤ latin_limit ->
    latin_entries e env -∗ cache_record h path ByteWidth (character_count (latin_text data)) NULL_loc 0 -∗
    latin_source h path q data -∗ latin_sized_actions env path q data -∗
    writer_call model runtime receiver token e h path ByteWidth x w (latin_text data).
  Proof.
    iIntros (Hcache Hn) "[Hfn Hentries] [Hheader Hcache] Hsrc Hactions".
    iIntros (wr nv Hv) "Hslot".
    change (val_to_Z nv i64 = Some (character_count (latin_text data))) in Hv.
    rewrite latin_text_count in Hv.
    iPoseProof (wp_ucs1lib_utf8_sized _ _ _ h _ _ _ data _ _ Hv Hn with
      "Hfn Hentries Hsrc Hslot Hactions") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hsrc [Hfail|Hok]]".
    - iLeft. iDestruct "Hfail" as "[$ Hdrop]".
      iApply (wp_wand with "Hdrop"). iIntros (r) "[$ Herr]".
      by iApply ("Herr" with "[$Hheader $Hcache] Hsrc").
    - iDestruct "Hok" as (route ->) "[Hpayload Hdrop]".
      iRight. iExists route, (latin_utf8 data). iFrame "Hcache Hpayload".
      iSplit. { iPureIntro. split; first done. by apply latin_output_room. }
      iIntros "Hpayload".
      iApply (wp_wand with "(Hdrop Hpayload)"). iIntros (r) "[$ Hpublish]".
      rewrite /writer_publication. iFrame "Hheader". iSplitR.
      + iPureIntro. rewrite /encode_relation Hcache. intros _. by apply latin_encoding.
      + by iApply "Hpublish".
  Qed.

  Definition latin_sized_input s :=
    (∃ env links path q data,
      ⌜path ≠ CompactData true ∧ Z.of_nat (length data) ≤ latin_limit ∧ s = latin_text data⌝ ∗
      fntbl_entry (ve_fill ve) (fill_body e) ∗ fill_accessors e links path ∗
      fill_services token e ∗ latin_entries e env ∗
      cache_record h path ByteWidth (character_count s) NULL_loc 0 ∗
      latin_source h path q data ∗ latin_sized_actions env path q data)%I.

  Lemma latin_sized_to_fill s :
    utf8_cache tm w x = None -> latin_sized_input s -∗ fill_input model runtime receiver token ve e h x w s.
  Proof.
    iIntros (Hcache) "(%env & %links & %path & %q & %data & %Hrow & Hfn & Haccess &
      Hservices & Hentries & Hrow & Hsrc & Heffect)".
    destruct Hrow as [Hpath [Hn ->]].
    iExists links, path, ByteWidth. iFrame "Hfn Haccess Hservices Hrow". iSplit; first done.
    iIntros "Hrow". by iApply (latin_writer_sized _ _ _ _ Hcache Hn with "Hentries Hrow Hsrc Heffect").
  Qed.
End Profile.
