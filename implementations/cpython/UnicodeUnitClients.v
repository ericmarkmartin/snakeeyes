From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import GCHeader GCTrackFrame NoMemoryGuard ReserveState
  InitReserve UnicodeClass UnicodeNewFrame UnicodeNewStorage CachedText Retain
  UnicodeSliceFrame UnicodeSliceLoan UnicodeSliceApi UnicodeSliceIdentity UnicodeSliceClients
  CharWrite UnicodeSliceRanges UnicodeUnitBindings UnicodeSliceUnits UnicodeSliceBounded.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeFromCode.
Require SnakeEyes.Examples.Text.Code.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  (* All four constructor bodies are linked. For a non-ASCII
     receiver the row loan depends on the selected source range. *)
  Theorem wp_client_substring_units client api e f u b get inc links new h N rt tbl :
    runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_substring api) -∗
    fntbl_entry api (ul_body e) -∗
    fntbl_entry (ul_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    us_calls e u b links new rt -∗
    new_services token new h (ch_new (us_character b)) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗
    ul_ranges_by model runtime receiver e links
      (us_supply model owned token oom gc d t interp cls mt b new rt) -∗
    ul_whole_entries (ul_same e) f get inc -∗ ul_types model runtime receiver f -∗
    argument_counts runtime receiver owned -∗ ul_clones model runtime receiver owned f -∗
    ul_errors model runtime e -∗
    fntbl_entry (ul_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    text_cache model runtime owned rt -∗ substring_spec model runtime receiver owned client.
  Proof.
    iIntros (Hrt) "Hclient Hapi Hlen #Hcalls Hsvc Hoom Hrows
      Hwhole Htypes Hcounts Hclone Hbad Hempty Hcache".
    iPoseProof "Hcalls" as "(_ & _ & _ & _ & _ & _ & _ & _ & #Hrt & _)".
    iApply (wp_client_substring_ranges with "Hclient Hapi Hlen [Hrows Hsvc Hoom]
      Hwhole Htypes Hcounts Hclone Hbad Hempty Hrt Hcache").
    by iApply (us_unit_rows model runtime receiver owned token oom gc d t interp cls mt
      e u b links new h N rt tbl Hrt with "Hcalls Hsvc Hoom Hrows").
  Qed.

  (* The range-independent allocation bound discharges all scanner
     obligations, including the Latin-1 word comparison. *)
  Theorem wp_client_substring_bounded client api e f u b get inc links new h N rt tbl :
    runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_substring api) -∗
    fntbl_entry api (ul_body e) -∗
    fntbl_entry (ul_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    us_calls e u b links new rt -∗
    new_services token new h (ch_new (us_character b)) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗
    ul_ranges_by model runtime receiver e links
      (us_funded model owned token oom gc d t interp cls mt new rt) -∗
    ul_whole_entries (ul_same e) f get inc -∗ ul_types model runtime receiver f -∗
    argument_counts runtime receiver owned -∗ ul_clones model runtime receiver owned f -∗
    ul_errors model runtime e -∗
    fntbl_entry (ul_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    text_cache model runtime owned rt -∗ substring_spec model runtime receiver owned client.
  Proof.
    iIntros (Hrt) "Hclient Hapi Hlen #Hcalls Hsvc Hoom Hrows
      Hwhole Htypes Hcounts Hclone Hbad Hempty Hcache".
    iApply (wp_client_substring_units client api e f u b get inc links new h N rt tbl Hrt
      with "Hclient Hapi Hlen Hcalls Hsvc Hoom [Hrows] Hwhole Htypes Hcounts Hclone Hbad Hempty Hcache").
    by iApply (us_funded_rows with "Hcalls Hrows").
  Qed.
End Client.
