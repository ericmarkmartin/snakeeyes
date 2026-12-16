From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Unary CString Reference Errors Codecs.
From SnakeEyes.CPython Require Import DiagnosticString DiagnosticServices DiagnosticLiteral
  UnicodeString UnicodeWorker UnicodeApi UnicodeDiagnostic.
From SnakeEyes.Examples.Names Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition input_too_long := ascii "input too long".

Section Overflow.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cls : O.
  Variable h : loc.
  Local Notation model := (exceptions_api em).
  Local Notation codec := (message_codec model).
  Local Notation access := (literal_access model runtime inner receiver cls).
  Local Notation entries := (site_entries em inner receiver owned).

  Definition overflow_effect :=
    ∀ w bytes err after, character_count bytes > max_int i64 ->
      set_string model cls input_too_long w err after ->
      decode_effect codec UTF8 None bytes w (Raised err) after.

  Lemma overflow_report s e :
    preserves_error_classes em -> overflow_effect ->
    access (str_overflow e) h (str_limit e) input_too_long -∗
    entries s e (str_report e) -∗
    □ ∀ data w, unicode_overflow codec runtime owned e data w.
  Proof.
    iIntros (Hkeep Heffect) "#Haccess #Hsite !>". iIntros (data w Hsize) "Hw".
    iPoseProof (wp_literal_bounded em runtime inner receiver owned cls
      (str_overflow e) h (str_limit e) input_too_long s e (str_report e) w
      ltac:(done) Hkeep with "Haccess Hsite Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hout".
    iDestruct "Hout" as (err after Hset) "Hw".
    iExists (Raised err), after. iSplit; first by iPureIntro; split; [eapply Heffect|].
    iFrame. iPureIntro. apply val_to_of_loc.
  Qed.

  (* Both occurrences of PyUnicode_FromString use the same function.
     The second input is the fixed fourteen-byte diagnostic. This bound
     stops the recursive setter call before any overflow can recur. *)
  Theorem wp_unicode_reported s e :
    preserves_error_classes em -> overflow_effect ->
    access (str_overflow e) h (str_limit e) input_too_long -∗
    entries s e (str_report e) -∗
    unsized_spec codec runtime owned (DecodeText UTF8) (str_decode (site_calls s)).
  Proof.
    iIntros (Hkeep Heffect) "#Haccess #Hsite".
    iPoseProof "Hsite" as "(_ & _ & _ & Hfn & Hlen & Hworker)".
    iApply (wp_utf8_string codec runtime owned e with "Hfn Hlen [Hworker]").
    - by iApply (frame_final_decoder with "Haccess Hworker").
    - by iApply (overflow_report s e Hkeep Heffect with "Haccess Hsite").
  Qed.

  Corollary wp_client_unicode_reported s e client :
    preserves_error_classes em -> overflow_effect ->
    fntbl_entry client (impl_client_unicode (str_decode (site_calls s))) -∗
    access (str_overflow e) h (str_limit e) input_too_long -∗
    entries s e (str_report e) -∗
    unsized_spec codec runtime owned (DecodeText UTF8) client.
  Proof.
    iIntros (Hkeep Heffect) "#Hclient Haccess Hsite".
    iPoseProof (wp_unicode_reported _ _ Hkeep Heffect with "Haccess Hsite") as "#Hapi".
    iIntros "!>" (p bytes w) "Hp Hw". iApply (wp_forward_ptr with "Hclient").
    by iApply ("Hapi" with "Hp Hw").
  Qed.
End Overflow.
