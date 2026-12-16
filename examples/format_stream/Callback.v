From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Text Metadata Calls StringBuffers
  SysOutput UnicodeFormat FormatScenario FormatStream.
From SnakeEyes.CAPI Require Import Binary Exception Reference CString BuildInput FormatArgs
  UnicodeFormat FormatStream.
Require SnakeEyes.Examples.FormatAlerts.Callback.
From SnakeEyes.Examples.FormatStream Require Import Code Proof.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Callback.
  Context `{!refinedcG Σ}.
  Variable m : output_model world obj error.
  Variable buffers : buffer_model world obj loc error.
  Variable types : call_model world obj error.
  Variable address : loc -> text.
  Variable fail_write : bool.
  Variable runtime : world -> option error -> iProp Σ.
  Variable receiver unicode : loc -> obj -> iProp Σ.
  Variable owned_error : loc -> error -> iProp Σ.
  Local Notation u := (FormatScenario.model types address fail_write).
  Local Notation arg := Examples.FormatAlerts.Callback.repr_input.

  (* Reuse the failing repr trace from the exception and warning clients.
     The caller gets its original exception reference back, even when
     discarding the formatting error changes the heap. *)
  Theorem wp_original_error client entry take (f : format_arg) h saved :
    fntbl_entry client (impl_client_capture take entry) -∗
    api m buffers u runtime receiver unicode Stdout one entry -∗
    get_raised_spec runtime owned_error take -∗
    cstring_fraction f.1 f.2 (ascii "%R") -∗ live_argument receiver h (Some Receiver) -∗
    runtime [] saved -∗
    WP call_pair client f.1 h {{ v,
      cstring_fraction f.1 f.2 (ascii "%R") ∗ live_argument receiver h (Some Receiver) ∗
      optional_ref owned_error saved v ∗ ∃ after,
      ⌜discard m saved FormatScenario.Lookup after_first after⌝ ∗ runtime after None }}.
  Proof.
    iIntros "Hfn Hentry Htake Hf Hx Hw".
    iPoseProof (wp_capture m buffers u runtime receiver unicode owned_error
      client entry take f h (arg h) saved [] with "Hfn Hentry Htake [Hf Hx] Hw") as "H".
    { iApply (Examples.FormatAlerts.Callback.input_iff receiver unicode f h). by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(Hin & $ & H)".
    iDestruct (Examples.FormatAlerts.Callback.input_iff receiver unicode f h with "Hin") as "[$ $]". iDestruct "H" as (after Hrun) "Hw".
    iExists after. iFrame. iPureIntro.
    apply (failed_before_lookup m buffers Stdout (operation u (arg h)) [] _ _
      saved (Examples.FormatAlerts.Callback.first_attempt types address fail_write h)) in Hrun.
    exact Hrun.
  Qed.
End Callback.
