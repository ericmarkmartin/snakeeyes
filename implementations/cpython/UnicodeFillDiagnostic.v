From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text Errors FormattedErrors StringMutation.
From SnakeEyes.CAPI Require Import Errors.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral
  UnicodeClass UnicodeData UnicodeMaximum UnicodeModifiable UnicodeMutable UnicodePrivate
  UnicodeReadFrame UnicodeReadBounds UnicodeReadAccess UnicodeReadDiagnostic UnicodeDiagnostic
  UnicodeWriteFrame UnicodeWrite UnicodeWriteDiagnostic UnicodeFill UnicodeFillFailure.
From SnakeEyes.Examples.StringMutation Require Import Code Prefix Fill.

Local Open Scope Z_scope.

Section Failures.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation errors := (exceptions_api em).

  Theorem wp_fill_value_error e m links client get write p nv jv cv index ch c flags data classes w :
    val_to_Z nv i64 = Some (Z.of_nat (length data)) -> val_to_Z jv i64 = Some index ->
    val_to_Z cv u32 = Some ch -> ch > class_limit c -> data ≠ [] ->
    preserves_error_classes em ->
    fntbl_entry client (impl_client_fill_read get write) -∗
    write_entries e m links write c -∗ mutable_text p (mo_base m) c flags data -∗
    write_input em runtime receiver owned classes e TooWide w -∗ runtime w None -∗
    WP fill_read client p nv jv cv {{ v, ⌜val_to_Z v u32 = Some (max_int u32)⌝ ∗
      mutable_text p (mo_base m) c flags data ∗
      raised_post runtime (write_raised em classes TooWide w) }}.
  Proof.
    iIntros (Hn Hj Hch Hlimit Hdata Hkeep) "Hfn Hentries Hrow Hinput Hw".
    iApply (wp_fill_too_wide e m links client get write p nv jv cv index ch c flags data _
      Hn Hj Hch Hlimit Hdata with "Hfn Hentries Hrow").
    by iApply (wp_write_report with "Hinput Hw"); first by right; right; right.
  Qed.

  (* The invalid position is checked after successful writes. The
     reader needs only the header and never loads a payload address. *)
  Theorem wp_fill_index_error inner cls h site u e m read links client get write
      p nv jv cv index ch c flags old w :
    val_to_Z nv i64 = Some (Z.of_nat (length old)) -> val_to_Z jv i64 = Some index ->
    val_to_Z cv u32 = Some ch -> ch ≤ class_limit c ->
    ¬ 0 ≤ index < Z.of_nat (length old) -> preserves_error_classes em ->
    fntbl_entry client (impl_client_fill_read get write) -∗
    write_entries e m links write c -∗ fntbl_entry get (char_read_body read) -∗
    char_checks read -∗ mutable_text p (mo_base m) c flags old -∗
    literal_access errors runtime inner receiver cls (cr_error read) h
      (cr_message read) char_index_message -∗
    site_input em inner receiver owned site u (cr_set read) (cr_message read) char_index_message w -∗
    runtime w None -∗
    WP fill_read client p nv jv cv {{ v, ⌜val_to_Z v u32 = Some (max_int u32)⌝ ∗
      filled_row p (mo_base m) c flags (length old) ch ∗
      raised_post runtime (set_string errors cls char_index_message w) }}.
  Proof.
    iIntros (Hn Hj Hch Hlimit Hmiss Hkeep)
      "Hfn Hwrite Hget Hchecks Hrow Haccess Hsite Hw".
    iApply (wp_fill_read _ _ _ _ _ _ _ _ _ _
      (fill_row p (mo_base m) c flags old ch) _ Hn Hj Hch
      with "Hfn [Hwrite] Hrow [Hget Hchecks Haccess Hsite Hw]").
    - by iApply (fill_step_mutable _ _ _ _ _ _ _ _ _ _ _ Hch Hlimit with "Hwrite").
    - rewrite Z.max_r; last lia. iIntros "Hrow".
      iEval (rewrite /fill_row fill_done) in "Hrow".
      iDestruct (publish_mutable with "Hrow") as "[Hheader [Hshape Hrest]]".
      have Hnone : at_index (replicate (length old) ch) index = None.
      { rewrite IndexBounds.at_index_none length_replicate /IndexBounds.in_range
          bool_decide_eq_false. done. }
      iApply (wp_char_miss _ _ _ _ _ _ _ Hj Hnone with "Hget Hchecks Hshape").
      iIntros "Hshape".
      iPoseProof (wp_literal_once em runtime inner receiver owned cls (cr_error read) h
        (cr_message read) char_index_message site u (cr_set read) w ltac:(done) Hkeep
        with "Haccess Hsite Hw") as "Hset".
      iApply (wp_wand with "Hset"). iIntros (v) "Hout". iSplit; first done.
      rewrite /filled_row. iFrame "Hheader Hout". by iFrame.
  Qed.
End Failures.
