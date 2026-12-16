From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Codecs Errors FormattedErrors.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.MessageError.
From SnakeEyes.CAPI Require Import Codecs Errors.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts CountedIdentity ReleaseCode
  Thread ThreadCounts MessageCounts DiagnosticString DiagnosticServices DiagnosticBuiltin.
From SnakeEyes.Examples.Errors Require Import Code.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : heap -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable em : error_format heap Id E.
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation state := (thread_rest γ ptr instance tls t rest).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation model := (exceptions_api em).

  Definition install_helpers e dealloc check :=
    (MessageError.set_spec em runtime receiver owned (install_text e t) ∗
     fntbl_entry (str_drop e) (ReleaseCode.impl_Py_DECREF dealloc check) ∗
     fntbl_entry check impl_snakeeyes_immortal_bit ∗
     deallocate_last γ ptr outside state finalize dealloc)%I.

  (* These actions are shared by unsized input and by diagnostics
     whose UTF-8 decoding is verified only for a fixed message. *)
  Lemma counted_message_actions e dealloc check :
    message_compatible outside finalize em ->
    install_helpers e dealloc check -∗ message_actions em runtime receiver owned e t.
  Proof.
    iIntros (Hmsg) "(Hset & Hd & Hcheck & Hfree)".
    iFrame "Hset". iSplit; first iApply counted_test.
    by iApply (counted_message_release with "Hd Hcheck Hfree").
  Qed.

  Definition text_helpers e dealloc check :=
    (unsized_spec (message_codec model) runtime owned (DecodeText UTF8) (str_decode e) ∗
      install_helpers e dealloc check)%I.

  Lemma counted_text_services e dealloc check :
    message_compatible outside finalize em ->
    text_helpers e dealloc check -∗ string_services em runtime receiver owned e t.
  Proof.
    iIntros (Hmsg) "[$ Hinstall]".
    by iApply (counted_message_actions with "Hinstall").
  Qed.

  (* The two clients link to the same thread state and internal setter.
     The valid exception class and diagnostic literal travel with the
     bad-internal runtime so their proofs never require duplicating them. *)
  Theorem wp_diagnostic_clients e set bad api diag fn get dealloc check cell system message :
    preserves_error_classes em -> bad_internal_model em ->
    message_compatible outside finalize em ->
    fntbl_entry set (impl_client_set_string api) -∗
    fntbl_entry bad (impl_client_bad_internal diag) -∗
    string_entries e api fn get tls -∗
    bad_internal_entries cell message e diag fn get tls -∗
    text_helpers e dealloc check -∗
    set_string_spec model runtime receiver set ∗
    builtin_spec model (bad_internal_state em runtime receiver cell system message)
      BadInternalCall bad.
  Proof.
    iIntros (Hkeep Hmodel Hmsg) "Hset Hbad Hapi Hdiag Hhelpers".
    iPoseProof (counted_thread_access γ ptr outside instance tls t rest) as "#Htls".
    iPoseProof (counted_text_services _ _ _ Hmsg with "Hhelpers") as "#Hservices".
    iSplitL "Hset Hapi".
    - by iApply (wp_client_set_string with "Hset Hapi Htls Hservices").
    - by iApply (wp_client_bad_internal with "Hbad Hdiag Htls Hservices").
  Qed.
End Counts.
