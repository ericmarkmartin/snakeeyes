From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation Errors FormattedErrors StringMutation.
From SnakeEyes.CAPI Require Import StringMutation.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral BadArgument
  BadArgumentASCII UTF8ASCII UTF8Diagnostic UnicodeClass UnicodeWriteFrame UnicodeWrite
  UnicodeWriteApi UnicodeWriteDiagnostic.
Require SnakeEyes.Examples.StringMutation.Proof.
From SnakeEyes.Examples.StringMutation Require Import Code.

Local Open Scope Z_scope.

Lemma ascii_write_bytes why : Forall ascii_range (write_bytes why).
Proof. destruct why; apply checked_ascii; vm_compute; done. Qed.

Section Sites.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable classes : problem -> O.
  Local Notation errors := (exceptions_api em).
  Local Notation codec := (message_codec errors).

  Definition write_ascii_input e why w :=
    (∃ inner s u cell h msg worker core rt,
      literal_access errors runtime inner receiver (write_exception em classes why)
        (write_symbol e cell why) h (write_literal e msg why) (write_bytes why) ∗
      match why with
      | NotCompact => ascii_argument em inner receiver owned cell msg s u (wr_bad e)
                        worker core rt w
      | _ => ascii_site em inner receiver owned s u (wr_set e) worker core rt
               (write_literal e msg why) (write_bytes why) w
      end)%I.

  Lemma write_ascii_site e why w :
    ascii_codec_effect codec -> write_ascii_input e why w -∗
    write_input em runtime receiver owned classes e why w.
  Proof.
    iIntros (Heffect) "Hinput".
    iDestruct "Hinput" as (inner s u cell h msg worker core rt) "[Haccess Hsite]".
    iExists inner, s, u, cell, h, msg. iFrame "Haccess".
    have Hbytes := ascii_write_bytes why.
    destruct why; try by iApply (ascii_site_input with "Hsite").
    by iApply (ascii_argument_input with "Hsite").
  Qed.

  Variable model : mutation_model W O E.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.

  (* The role of classes is limited to the three explicit setters.
     The wrong-type path uses the builtin class of PyErr_BadArgument. *)
  Lemma wp_write_messages e m links api :
    preserves_error_classes em -> ascii_codec_effect codec ->
    write_errors_preserved em classes model ->
    write_entries e m links api CompactASCII -∗
    write_rows model runtime (storage_ref owned building Characters) m -∗
    (□ ∀ why w, ⌜write_failure why⌝ -∗ write_ascii_input e why w) -∗
    write_api model runtime owned building api.
  Proof.
    iIntros (Hkeep Heffect Hstate) "Hentries Hrows #Hsites".
    iApply (wp_write_char_api with "Hentries Hrows").
    iApply (write_reports_from_literals em runtime receiver owned classes model _ e Hkeep Hstate).
    iIntros "!>" (why w Hwhy). by iApply (write_ascii_site with "(Hsites [//])").
  Qed.

  Theorem wp_client_write_messages e m links client api :
    preserves_error_classes em -> ascii_codec_effect codec ->
    write_errors_preserved em classes model ->
    fntbl_entry client (impl_client_write api) -∗
    write_entries e m links api CompactASCII -∗
    write_rows model runtime (storage_ref owned building Characters) m -∗
    (□ ∀ why w, ⌜write_failure why⌝ -∗ write_ascii_input e why w) -∗
    write_api model runtime owned building client.
  Proof.
    iIntros (Hkeep Heffect Hstate) "Hfn Hentries Hrows Hsites".
    iApply (Examples.StringMutation.Proof.wp_write with "Hfn").
    by iApply (wp_write_messages with "Hentries Hrows Hsites").
  Qed.
End Sites.
