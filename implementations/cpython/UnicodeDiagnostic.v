From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Unary Binary CString Reference Errors Codecs.
From SnakeEyes.CPython Require Import Thread DiagnosticCall DiagnosticString
  DiagnosticServices DiagnosticLiteral UnicodeSized UnicodeString UnicodeWorker UnicodeApi.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record string_site := StringSite {
  site_calls : string_helpers; site_set : loc; site_get : loc;
  site_tls : loc; site_thread : loc
}.

Section Diagnostic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation model := (exceptions_api em).
  Local Notation codec := (message_codec model).
  Local Notation valid := (class_valid (exceptions model)).

  (* Internal diagnostics can bypass the public PyErr_SetString wrapper.
     Their thread loan, message actions and decoder are identical. *)
  Definition site_decoder s e (decode : iProp Σ) :=
    (thread_access inner (site_tls s) (site_thread s) ∗
     message_actions em inner receiver owned (site_calls s) (site_thread s) ∗
     fntbl_entry (str_decode (site_calls s)) (unicode_string_body e) ∗
     strlen_spec (str_length e) ∗ decode)%I.

  Definition string_site_with s e api (decode : iProp Σ) :=
    (string_entries (site_calls s) api (site_set s) (site_get s) (site_tls s) ∗
      site_decoder s e decode)%I.

  Definition site_entries s e api :=
    string_site_with s e api (final_decoder codec inner owned (str_stateful e)).

  Definition site_input s e api p data w :=
    string_site_with s e api (utf8_input codec inner owned (str_stateful e) p data w).

  Lemma site_for_input s e api p data w :
    site_entries s e api -∗ site_input s e api p data w.
  Proof.
    iIntros "($ & $ & $ & $ & $ & Hdecoder)". by iApply final_input.
  Qed.

  (* A bounded literal reaches the actual constructor without any
     requirement to handle overflow by recursively calling this setter. *)
  Theorem wp_set_string_once s e api h p cls data w :
    character_count data ≤ max_int i64 -> preserves_error_classes em -> valid w cls ->
    site_input s e api p data w -∗ receiver h cls -∗ cstring p data -∗ inner w None -∗
    WP call_pair api h p {{ _, receiver h cls ∗ cstring p data ∗
      raised_post inner (set_string model cls data w) }}.
  Proof.
    iIntros (Hsize Hkeep Hvalid)
      "(Hcode & Hthread & Hactions & Hdecode & Hlen & Hworker) Hcls Hp Hw".
    iApply (wp_set_string_input em inner receiver owned _ _ _ _ _ _ _ _ _ _ _
      Hkeep Hvalid with "Hcode Hthread Hactions Hcls Hw"). iIntros "Hw".
    iApply (wp_utf8_string_once with "Hdecode Hlen Hworker [] Hp Hw").
    iIntros (Hlarge). lia.
  Qed.

  Theorem wp_set_string_bounded s e api h p cls data w :
    character_count data ≤ max_int i64 -> preserves_error_classes em -> valid w cls ->
    site_entries s e api -∗ receiver h cls -∗ cstring p data -∗ inner w None -∗
    WP call_pair api h p {{ _, receiver h cls ∗ cstring p data ∗
      raised_post inner (set_string model cls data w) }}.
  Proof.
    iIntros (Hsize Hkeep Hvalid) "Hsite Hcls Hp Hw".
    iApply (wp_set_string_once s e _ _ _ _ _ _ Hsize Hkeep Hvalid with "[Hsite] Hcls Hp Hw").
    by iApply site_for_input.
  Qed.

  Variable cls : O.
  Variable cell h p : loc.
  Variable data : list Z.
  Local Notation access := (literal_access model runtime inner receiver cls cell h p data).

  Theorem wp_literal_once s e api w :
    character_count data ≤ max_int i64 -> preserves_error_classes em ->
    access -∗ site_input s e api p data w -∗ runtime w None -∗
    WP text_set api cell p {{ _, raised_post runtime (set_string model cls data w) }}.
  Proof.
    iIntros (Hsize Hkeep) "#Haccess Hentries Hw".
    iDestruct ("Haccess" with "Hw") as "(%Hvalid & Hsym & Hcls & Hmsg & Hw & Hclose)".
    iApply (wp_text_set with "Hsym"). iIntros "Hsym".
    iPoseProof (wp_set_string_once _ _ _ _ _ _ _ _ Hsize Hkeep Hvalid
      with "Hentries Hcls Hmsg Hw") as "Hset".
    iApply (wp_wand with "Hset"). iIntros (v) "(Hcls & Hmsg & Hout)".
    iDestruct "Hout" as (err after Hstep) "Hw".
    iExists err, after. iSplit; first done.
    by iApply ("Hclose" with "Hsym Hcls Hmsg Hw").
  Qed.

  Theorem wp_literal_bounded s e api w :
    character_count data ≤ max_int i64 -> preserves_error_classes em ->
    access -∗ site_entries s e api -∗ runtime w None -∗
    WP text_set api cell p {{ _, raised_post runtime (set_string model cls data w) }}.
  Proof.
    iIntros (Hsize Hkeep) "Haccess Hentries Hw".
    iApply (wp_literal_once s e _ _ Hsize Hkeep with "Haccess [Hentries] Hw").
    by iApply site_for_input.
  Qed.

  (* The same loan can frame the diagnostic credentials while a
     non-overflowing conversion calls the worker directly. *)
  Lemma frame_final_decoder api :
    access -∗ final_decoder codec inner owned api -∗ final_decoder codec runtime owned api.
  Proof.
    iIntros "#Haccess #Hdecoder !>" (q iv errors bytes policy w Hi) "Hq Herrors Hw".
    iDestruct ("Haccess" with "Hw") as "(_ & Hsym & Hcls & Hmsg & Hw & Hclose)".
    iApply (wp_wand with "(Hdecoder [//] Hq Herrors Hw)").
    iIntros (v) "($ & $ & Hout)". iDestruct "Hout" as (out after Hout) "Hresult".
    iExists out, after. iSplit; first done. destruct out; iDestruct "Hresult" as "[$ Hw]";
      by iApply ("Hclose" with "Hsym Hcls Hmsg Hw").
  Qed.
End Diagnostic.
