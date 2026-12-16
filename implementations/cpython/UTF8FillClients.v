From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary Binary StringBuffers Forward.
From SnakeEyes.CPython Require Import UnicodeData UnicodeUnit UTF8ViewRead UTF8ViewEnsure
  UTF8ViewFrame UTF8ViewExport UTF8ViewWarm UTF8ViewSlot UTF8ViewApi UTF8ViewClients
  UTF8FillFrame UTF8FillResult UTF8FillRows UTF8FillKnown UTF8Fill.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ve : view_env.
  Variable e : fill_env.
  Variable links : data_links.
  Variable h : loc.
  Variable path : unicode_path.
  Variable width : unicode_width.
  Variable n : Z.
  Variable bytes : list byte.
  Variable Err R : iProp Σ.
  Local Notation cold := (cache_record h path width n NULL_loc 0).
  Local Notation stored k := (published_cache token h path width n k bytes).
  Local Notation delivery := (cold_delivery token h path width n bytes Err R).
  Local Notation prepared := (encode_known e h path width n bytes Err R).

  Definition cold_services :=
    (fntbl_entry (ve_fill ve) (fill_body e) ∗ fill_accessors e links path ∗
      fill_services token e ∗ prepared ∗
      (R -∗ WP Call (Val (fe_nomem e)) [] {{ _, Err }}))%I.

  Lemma wp_cold_ensure :
    path ≠ CompactData true -> Z.of_nat (length bytes) < max_int i64 ->
    view_router ve -∗ cold_services -∗ cold -∗
    WP call_ptr (ve_ensure ve) h {{ view_status (view_ready h delivery) }}.
  Proof.
    iIntros (Hpath Hn) "[Hentries Hensure] (Hfn & Haccess & Hservices & Hencode & Hnomem) Hrow".
    iDestruct (cache_record_loan _ _ _ _ _ _ Hpath with "Hrow") as "[Hmeta Hclose]".
    iApply (wp_unicode_ensure_utf8 with "Hensure Hentries [] Hmeta").
    { iApply wp_if_precond_null. }
    rewrite bool_decide_true; last done. iIntros "Hmeta". iDestruct ("Hclose" with "Hmeta") as "[Hheader Hcache]".
    iApply (wp_unicode_fill_utf8 with "Hfn Haccess Hservices Hheader"). iIntros "Hheader".
    by iApply (fill_known with "[$Hheader $Hcache] Hencode Hnomem").
  Qed.

  Definition cold_post q old (v : val) :=
    (view_receiver h true ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ view_written q old (-1) ∗ cold ∗ Err) ∨
       (∃ k, ⌜v = val_of_loc k⌝ ∗ view_written q old (Z.of_nat (length bytes)) ∗
         read_loan k (byte_val <$> bytes) v (stored k ∗ R))))%I.

  Theorem wp_client_utf8_cold client api q old :
    path ≠ CompactData true -> Z.of_nat (length bytes) < max_int i64 ->
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api ve -∗ cold_services -∗
    view_receiver h true -∗ cold -∗ size_out q old None -∗
    WP call_pair client h q {{ cold_post q old }}.
  Proof.
    iIntros (Hpath Hn) "Hclient (Hfn & Hchecks & #Hrouter) Hservices Htype Hcold Hslot".
    iApply (wp_forward [("receiver", PtrOp); ("length", PtrOp)]
      client api [val_of_loc h; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    iDestruct "Hrouter" as "[#Hentries #Hensure]".
    iPoseProof (wp_view_export _ _ _ _ _ true (λ k m, (view_receiver h true ∗ delivery k m)%I)
      with "Hfn Hchecks Hentries Htype Hslot [Hservices Hcold]") as "Hcall".
    { iIntros "Htype". iPoseProof (wp_cold_ensure Hpath Hn with
        "[$Hentries $Hensure] Hservices Hcold") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (r) "(%status & %Hr & Hready)".
      iExists status. iSplit; first done. rewrite /view_ready. case_bool_decide; first by iFrame.
      iDestruct "Hready" as (k size) "[Hmeta Hclose]". iExists k, size.
      iFrame "Hmeta". iIntros "Hmeta". iFrame "Htype". by iApply "Hclose". }
    iApply (wp_wand with "Hcall"). iIntros (v) "(%k & %m & -> & Hwritten & Htype & Hdelivery)".
    iFrame "Htype". iDestruct "Hdelivery" as "[[%Heq Hfail]|[-> Hgood]]".
    - destruct Heq as [-> ->]. iLeft. by iFrame.
    - iRight. iExists k. by iFrame.
  Qed.
  (* A second generated call with a NULL size slot uses exactly the
     pointer and bytes returned by the first. No second encoder or
     exception-reporting obligation is needed. *)
  Theorem wp_client_utf8_cold_repeat client api q old :
    path ≠ CompactData true -> Z.of_nat (length bytes) < max_int i64 ->
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api ve -∗ cold_services -∗
    view_receiver h true -∗ cold -∗ size_out q old None -∗
    WP call_pair client h q {{ v,
      (⌜v = val_of_loc NULL_loc⌝ ∗ view_written q old (-1) ∗ view_receiver h true ∗ cold ∗ Err) ∨
      (∃ k, ⌜v = val_of_loc k⌝ ∗ view_written q old (Z.of_nat (length bytes)) ∗
        WP call_pair client h NULL_loc {{ r, ⌜r = v⌝ ∗ view_receiver h true ∗
          read_loan k (byte_val <$> bytes) r (stored k ∗ R) }}) }}.
  Proof.
    iIntros (Hpath Hn) "#Hclient #Hapi Hservices Htype Hcold Hslot".
    iPoseProof (wp_client_utf8_cold _ _ _ _ Hpath Hn with
      "Hclient Hapi Hservices Htype Hcold Hslot") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Htype [Hbad|Hgood]]".
    - iLeft. iDestruct "Hbad" as "($ & $ & $ & $)". done.
    - iRight. iDestruct "Hgood" as (k ->) "[Hsize Hloan]".
      iDestruct (read_close with "Hloan") as "[Hstored HR]".
      iPoseProof (published_cache_loan token h path width n k bytes (stored k ∗ R)%I
        Hpath with "Hstored [HR]") as "Hkept"; first by iIntros "$".
      iDestruct (view_kept_test with "Hkept") as "(%Hk & #Hb & Hkept)".
      iExists k. iFrame "Hsize". iSplit; first done.
      iPoseProof (wp_client_utf8_hot _ _ _ _ NULL_loc None with
        "Hclient Hapi Htype Hkept [//]") as "Hhot".
      iApply (wp_wand with "Hhot"). iIntros (r) "[$ [_ Hloan]]".
      iAssert (⌜val_to_loc r = Some k⌝)%I as %Hr; first by iDestruct "Hloan" as "[$ _]".
      iFrame. iPureIntro. destruct (val_of_to_loc _ _ Hr) as [->|[_ Hnull]]; [done|contradiction].
  Qed.
End Clients.
