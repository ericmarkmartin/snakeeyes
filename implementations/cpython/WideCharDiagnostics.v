From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors WideText FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Reference Errors WideText.
From SnakeEyes.CPython Require Import DiagnosticInternal DiagnosticServices DiagnosticLiteral UnicodeDiagnostic
  BadArgument Thread NoMemoryCode NoMemoryApi UCS4Api WideCharFrame WideCharError
  WideCharValidate WideCharFinish WideCharCopyApi.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition wide_embedded_message := ascii "embedded null character".

Section Diagnostics.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation errors := (exceptions_api em).
  Local Notation wrong := (builtin_class errors Errors.BadArgument).
  Local Notation access := (literal_access errors runtime inner receiver).

  (* The NULL path is site-specific. The wrong-type path uses the
     shared PyErr_BadArgument body and its internal string setter. *)
  Lemma wa_link_errors e alloc d cell h msg site u :
    preserves_error_classes em ->
    literal_effect errors wrong bad_argument_bytes (fail model ExpectedText) ->
    diagnostic_entries d (wc_bad e) -∗ diagnostic_access runtime d -∗
    diagnostic_install runtime d (wc_file e) (wa_line alloc) (fail model BadArgument) -∗
    access wrong cell h msg bad_argument_bytes -∗
    argument_entries em inner receiver owned cell msg site u (wc_wrong e) -∗
    wa_errors model runtime e alloc.
  Proof.
    iIntros (Hkeep Heffect) "#Hbad #Haccess #Hinstall #Hwrong #Hentries". iSplit.
    - iIntros "!>" (w) "Hw".
      iApply (wp_internal_report _ _ _ _ (wa_line alloc) with "Hbad Haccess Hinstall Hw").
      by destruct alloc.
    - iIntros "!>" (w) "Hw".
      iPoseProof (wp_bad_argument_once em runtime inner receiver owned cell h msg
        site u (wc_wrong e) w _ Hkeep Heffect with "Hwrong [Hentries] Hw") as "Hrun".
      { by iApply argument_for_input. }
      iApply (wp_wand with "Hrun"). by iIntros (r) "[_ $]".
  Qed.

  Lemma wa_link_embedded e cls h site u :
    preserves_error_classes em ->
    (∀ w err after, set_string errors cls wide_embedded_message w err after ->
      fail model EmbeddedNUL w err after) ->
    access cls (wc_value e) h (wc_embedded e) wide_embedded_message -∗
    site_entries em inner receiver owned site u (wc_set e) -∗
    ucs_failure model runtime EmbeddedNUL (wa_report e).
  Proof.
    iIntros (Hkeep Heffect) "#Haccess #Hentries !>". iIntros (w) "Hw".
    iPoseProof (wp_literal_bounded em runtime inner receiver owned cls
      (wc_value e) h (wc_embedded e) wide_embedded_message site u (wc_set e) w
      ltac:(done) Hkeep with "Haccess Hentries Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(%err & %after & %Hfail & Hw)".
    iExists err, after. iFrame. by iPureIntro; apply Heffect.
  Qed.

  Lemma wa_link_nomemory e (pending : loc -> E -> iProp Σ) m helper xdec dec get tls t :
    (∀ w x s err after, string_view (strings model) w x s ->
      set_builtin errors NoMemory w err after ->
      allocate model Wide (terminated s) w (Raised err) after) ->
    fntbl_entry (wc_nomemory e) (impl_PyErr_NoMemory helper get) -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗ thread_access runtime tls t -∗
    reporter m helper xdec dec -∗ reporter_access errors runtime pending m t -∗
    wa_nomemory model runtime e.
  Proof.
    iIntros (Heffect) "Hapi Hget Htls Hentries Haccess".
    iPoseProof (wp_PyErr_NoMemory with "Hapi Hget Htls Hentries Haccess") as "#Hreport".
    iIntros "!>" (w x s Hview) "Hw". iApply (wp_wand with "(Hreport Hw)").
    iIntros (r) "(_ & %err & %after & %Hstep & Hw)".
    iExists err, after. iFrame. iPureIntro. by eapply Heffect.
  Qed.
End Diagnostics.
