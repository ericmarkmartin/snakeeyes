From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Unary Ternary CString Reference Errors.
From SnakeEyes.CPython Require Import BadArgumentCode Thread DiagnosticCode DiagnosticCall
  DiagnosticString DiagnosticServices DiagnosticLiteral UnicodeWorker UnicodeString UnicodeApi UnicodeDiagnostic.
From SnakeEyes.Examples.Errors Require Import Code Proof.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bad_argument_bytes := ascii "bad argument type for built-in operation".

Section Argument.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cell h msg : loc.
  Local Notation model := (exceptions_api em).
  Local Notation cls := (builtin_class model BadArgument).
  Local Notation codec := (message_codec model).
  Local Notation access := (literal_access model runtime inner receiver cls cell h msg
    bad_argument_bytes).

  (* PyErr_BadArgument calls the internal setter with its own thread
     argument. It needs no entry for the public PyErr_SetString. *)
  Definition argument_site s e api (decode : iProp Σ) :=
    (fntbl_entry api (impl_PyErr_BadArgument cell msg (site_set s) (site_get s)) ∗
      fntbl_entry (site_get s) (impl__PyThreadState_GET (site_tls s)) ∗
      fntbl_entry (site_set s) (string_body (site_calls s)) ∗
      site_decoder em inner receiver owned s e decode)%I.

  Definition argument_input s e api w :=
    argument_site s e api (utf8_input codec inner owned (str_stateful e) msg bad_argument_bytes w).

  Definition argument_entries s e api :=
    argument_site s e api (final_decoder codec inner owned (str_stateful e)).

  Lemma argument_for_input s e api w :
    argument_entries s e api -∗ argument_input s e api w.
  Proof.
    iIntros "($ & $ & $ & $ & $ & $ & $ & Hdecode)". by iApply final_input.
  Qed.

  (* A single invocation needs UTF-8 decoding only for this literal.
     Message construction can replace the intended TypeError. *)
  Theorem wp_bad_argument_once s e api w step :
    preserves_error_classes em -> literal_effect model cls bad_argument_bytes step ->
    access -∗ argument_input s e api w -∗ runtime w None -∗
    WP Call (Val api) [] {{ r, ⌜val_to_Z r i32 = Some 0⌝ ∗ raised_post runtime (step w) }}.
  Proof.
    iIntros (Hkeep Heffect) "#Haccess
      (Hapi & Hget & Hset & Htls & Hactions & Hdecode & Hlen & Hinput) Hw".
    iDestruct ("Haccess" with "Hw") as "(%Hvalid & Hsym & Hcls & Hmsg & Hw & Hclose)".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iApply (wp_thread_literal inner _ api (site_get s) (site_thread s) cell h msg (site_set s)
      (i2v 0 i32) w None with "Hapi Hthread Hw"); [done|done|done|done|].
    iIntros "Hw". iFrame "Hsym". iIntros "Hsym".
    iPoseProof (wp_install_text_call em inner receiver owned (site_calls s) (site_set s)
      (site_thread s) h msg cls bad_argument_bytes w Hkeep Hvalid
      with "Hset Hactions Hcls [Hdecode Hlen Hinput Hmsg Hw]") as "Hinstall".
    { iApply (wp_utf8_string_once with "Hdecode Hlen Hinput [] Hmsg Hw").
      iIntros (Hlarge).
      have Hsize : character_count bad_argument_bytes ≤ max_int i64 by done. lia. }
    iApply (wp_wand with "Hinstall"). iIntros (v) "(Hcls & Hmsg & Hout)".
    iDestruct "Hout" as (err after Hstep) "Hw".
    iSplit; first done. iExists err, after. iSplit; first by iPureIntro; apply Heffect.
    by iApply ("Hclose" with "Hsym Hcls Hmsg Hw").
  Qed.

  Theorem wp_PyErr_BadArgument s e api :
    preserves_error_classes em ->
    literal_effect model cls bad_argument_bytes (set_builtin model BadArgument) ->
    access -∗ argument_entries s e api -∗ builtin_spec model runtime BadArgument api.
  Proof.
    iIntros (Hkeep Heffect) "#Haccess #Hentries !>". iIntros (w) "Hw".
    iApply (wp_bad_argument_once s e api w _ Hkeep Heffect with "Haccess [Hentries] Hw").
    by iApply argument_for_input.
  Qed.

  Theorem wp_client_bad_argument s e client api :
    preserves_error_classes em ->
    literal_effect model cls bad_argument_bytes (set_builtin model BadArgument) ->
    fntbl_entry client (impl_client_bad_argument api) -∗
    access -∗ argument_entries s e api -∗ builtin_spec model runtime BadArgument client.
  Proof.
    iIntros (Hkeep Heffect) "Hclient Haccess Hentries".
    iApply (wp_builtin _ _ BadArgument with "Hclient").
    by iApply (wp_PyErr_BadArgument with "Haccess Hentries").
  Qed.
End Argument.
