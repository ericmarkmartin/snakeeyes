From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Result Text Codecs Errors FormattedErrors StringMutation.
From SnakeEyes.CAPI Require Import Errors Text StringMutation.
From SnakeEyes.CPython Require Import DiagnosticServices UTF8ASCII UnicodeClass
  UnicodeReadFrame UnicodeReadBounds UnicodeReadApi UnicodeWriteFrame UnicodeWrite
  UnicodeWriteApi UnicodeWriteDiagnostic UnicodeWriteSites.
From SnakeEyes.Examples.StringMutation Require Import Code Prefix Fill FillApi Proof.

(* In a binding that shares the index error literal, the same physical
   entry points and global loan can serve both operations. *)
Definition shared_index_error read write :=
  cr_error read = wr_index write ∧ cr_message read = wr_index_message write ∧
    cr_set read = wr_set write.

Section Fill.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable classes : problem -> O.
  Variable model : mutation_model W O E.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.
  Local Notation text_model := (strings (codecs model)).
  Local Notation codec := (message_codec (exceptions_api em)).
  Local Notation sites := (write_ascii_input em runtime receiver owned classes).

  Definition read_errors_preserved :=
    ∀ w err after, write_raised em classes InvalidIndex w err after ->
      fail_text text_model StringIndex w err after.

  Lemma read_error_from_write_site e read :
    shared_index_error read e -> preserves_error_classes em ->
    ascii_codec_effect codec -> read_errors_preserved ->
    (□ ∀ why w, ⌜write_failure why⌝ -∗ sites e why w) -∗
    char_errors text_model runtime read.
  Proof.
    iIntros ([Herror [Hmsg Hset]] Hkeep Hcodec Hread) "#Hsites !>". iIntros (w) "Hw".
    have Hwhy : write_failure InvalidIndex by right; left.
    iPoseProof (write_ascii_site _ _ _ _ _ e InvalidIndex w Hcodec with "(Hsites [//])")
      as "Hinput".
    iPoseProof (wp_write_report _ _ _ _ _ _ _ _ Hwhy Hkeep with "Hinput Hw") as "Hcall".
    rewrite /char_read_error Herror Hmsg Hset.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hout".
    iDestruct "Hout" as (err after Hraised) "Hw".
    iExists err, after. iFrame. by iPureIntro; apply Hread.
  Qed.

  Theorem wp_linked_fill e m reader links client read write p nv jv cv x old index ch w :
    size_value nv (Z.of_nat (length old)) -> size_value jv index -> code_value cv ch ->
    storage_view model Characters w x old ->
    shared_index_error reader e -> preserves_error_classes em ->
    ascii_codec_effect codec -> write_errors_preserved em classes model -> read_errors_preserved ->
    fntbl_entry client (impl_client_fill_read read write) -∗
    write_entries e m links write CompactASCII -∗ fntbl_entry read (char_read_body reader) -∗
    char_checks reader -∗ char_rows text_model runtime owned reader links -∗
    write_rows model runtime (storage_ref owned building Characters) m -∗
    (□ ∀ why mid, ⌜write_failure why⌝ -∗ sites e why mid) -∗
    storage_ref owned building Characters p x old -∗ runtime w None -∗
    WP fill_read client p nv jv cv {{ fill_result model runtime owned building p x old ch index w }}.
  Proof.
    iIntros (Hn Hj Hch Hview Hshared Hkeep Hcodec Hwrite Hread)
      "Hfn Hwrite Hread Hchecks Hrows Hcells #Hsites Hp Hw".
    iApply (wp_client_fill_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Hj Hch Hview
      with "Hfn [Hwrite Hcells] [Hread Hchecks Hrows] Hp Hw").
    - by iApply (wp_write_messages with "Hwrite Hcells Hsites").
    - iApply (wp_read_char_api with "Hread Hchecks [Hrows]").
      + by iApply char_row_loans.
      + by iApply (read_error_from_write_site with "Hsites").
  Qed.
End Fill.
