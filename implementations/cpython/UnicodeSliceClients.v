From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors.
From SnakeEyes.CAPI Require Import Reference Text.
From SnakeEyes.CPython Require Import CachedText UnicodeEmpty DiagnosticServices DiagnosticLiteral
  UnicodeDiagnostic UnicodeReadDiagnostic Retain UnicodeSliceFrame UnicodeSliceLoan
  UnicodeSliceRanges UnicodeSliceApi UnicodeSliceIdentity.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeFromCode.
Require SnakeEyes.Examples.Text.Code SnakeEyes.Examples.Text.Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Lemma ul_singleton e rt :
    fntbl_entry (ul_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    text_cache model runtime owned rt -∗ ul_empty_result model runtime owned e.
  Proof.
    iIntros "#Hfn #Hrt #Hcache !>" (w) "Hw".
    iPoseProof (wp_unicode_get_empty with "Hfn Hrt") as "Hempty".
    iPoseProof (wp_cached_text _ _ _ _ _ _ _ _ (CacheEmpty rt)
      with "Hcache Hw Hempty") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%x & [_ %Hstep] & Href)".
    iExists (Returned x), w. by iFrame.
  Qed.

  (* Both text APIs use the same literal but may be linked to
     different sites and different exception-state projections. *)
  Lemma ul_report_index (em : error_format W O E) inner cls h e site u :
    preserves_error_classes em ->
    (∀ w err after, set_string (exceptions_api em) cls char_index_message w err after ->
      fail_text model StringIndex w err after) ->
    literal_access (exceptions_api em) runtime inner receiver cls
      (ul_error e) h (ul_message e) char_index_message -∗
    site_entries em inner receiver owned site u (ul_set e) -∗ ul_errors model runtime e.
  Proof.
    iIntros (Hkeep Hstep). iIntros "#Haccess #Hsite !>" (w) "Hw".
    iPoseProof (wp_literal_bounded em runtime inner receiver owned cls
      (ul_error e) h (ul_message e) char_index_message site u (ul_set e) w
      ltac:(done) Hkeep with "Haccess Hsite Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%err & %after & %Hout & Hw)".
    iExists err, after. iFrame. by iPureIntro; apply Hstep.
  Qed.

  Theorem wp_client_substring_ranges client api e f get inc links rt :
    fntbl_entry client (Code.impl_client_substring api) -∗
    fntbl_entry api (ul_body e) -∗
    fntbl_entry (ul_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    ul_ranges model runtime receiver owned e links -∗
    ul_whole_entries (ul_same e) f get inc -∗ ul_types model runtime receiver f -∗
    argument_counts runtime receiver owned -∗ ul_clones model runtime receiver owned f -∗
    ul_errors model runtime e -∗
    fntbl_entry (ul_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    text_cache model runtime owned rt -∗ substring_spec model runtime receiver owned client.
  Proof.
    iIntros "Hclient Hapi Hlen Hrows Hentries Htypes Hcounts Hclones Hbad Hempty Hrt Hcache".
    iApply (Examples.Text.Proof.wp_substring with "Hclient").
    iApply (wp_substring_ranges with "Hapi Hlen Hrows [Hentries Htypes Hcounts Hclones] Hbad").
    - by iApply (wp_unchanged_api with "Hentries Htypes Hcounts Hclones").
    - by iApply (ul_singleton with "Hempty Hrt Hcache").
  Qed.

  Theorem wp_client_substring_api client api e f get inc links rt :
    fntbl_entry client (Code.impl_client_substring api) -∗
    fntbl_entry api (ul_body e) -∗
    fntbl_entry (ul_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    ul_rows model runtime receiver owned e links -∗
    ul_whole_entries (ul_same e) f get inc -∗ ul_types model runtime receiver f -∗
    argument_counts runtime receiver owned -∗ ul_clones model runtime receiver owned f -∗
    ul_errors model runtime e -∗
    fntbl_entry (ul_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    text_cache model runtime owned rt -∗ substring_spec model runtime receiver owned client.
  Proof.
    iIntros "Hclient Hapi Hlen Hrows Hentries Htypes Hcounts Hclones Hbad Hempty Hrt Hcache".
    iPoseProof (ul_ranges_of_rows with "Hrows") as "Hranges".
    by iApply (wp_client_substring_ranges with "Hclient Hapi Hlen Hranges
      Hentries Htypes Hcounts Hclones Hbad Hempty Hrt Hcache").
  Qed.
End Clients.
