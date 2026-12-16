From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Exception Text Metadata
  Calls FormatSyntax FormatFields UnicodeFormat WriterTrace FormatScenario FormattedErrors.
From SnakeEyes.CAPI Require Import Binding Ternary Exception Reference BuildInput CString
  Ssize FormatArgs UnicodeFormat FormatAlerts.
From SnakeEyes.Examples.FormatAlerts Require Import Code Proof.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition repr_input (h : loc) : input obj :=
  (ascii "%R", [Field ordinary (Show Repr (h,Receiver))]).

Lemma parses h : accepts (max_int ssize_t) (repr_input h).1 (repr_input h).2.
Proof. split; first done. repeat constructor; done. Qed.

Section Callbacks.
  Context `{!refinedcG Σ}.
  Variable types : call_model world obj error.
  Variable address : loc -> text.
  Variable fail_write : bool.
  Variable runtime : world -> option error -> iProp Σ.
  Variable receiver unicode : loc -> obj -> iProp Σ.
  Variable owned_error : loc -> error -> iProp Σ.
  Variable em : error_format world obj error.
  Variable wm : warning_format world obj error.
  Local Notation m := (FormatScenario.model types address fail_write).
  Local Notation make := (λ h, operation m (repr_input h)).
  Local Notation loan := (λ h, live_argument receiver h (Some Receiver)).

  Lemma input_iff f h :
    given receiver unicode one f [val_of_loc h] (repr_input h) ⊣⊢
    cstring_fraction f.1 f.2 (ascii "%R") ∗ loan h.
  Proof.
    rewrite /given /MessageProduction.inputs /loans /repr_input /= !right_id.
    iSplit.
    - by iIntros "[[_ $] [_ $]]".
    - iIntros "[$ $]". iSplit; iPureIntro.
      + apply parses.
      + split; [done|repeat constructor].
  Qed.

  Lemma first_attempt h :
    effect_at (make h) [] (Raised FormatScenario.Lookup) after_first.
  Proof.
    apply (aborted_at (writer m) _ _ _ _ [EnterRepr]); last by intros.
    apply failed_at. apply first_call.
  Qed.

  (* The identity of the exception returned to C is independent of
     the requested class. A previous error may have been cleared by
     running a finalizer before calling the method. *)
  Theorem wp_renderer_error client entry take c cls (f : format_arg) h saved w :
    (forall r, clear_effect (clear em) saved w r <-> r = []) ->
    fntbl_entry client (impl_client_capture take entry) -∗
    error_api m runtime receiver unicode em one entry -∗
    get_raised_spec runtime owned_error take -∗ present receiver c cls -∗
    cstring_fraction f.1 f.2 (ascii "%R") -∗ loan h -∗ runtime w saved -∗
    WP call_three client c (val_of_loc f.1) h {{ v,
      present receiver c cls ∗ cstring_fraction f.1 f.2 (ascii "%R") ∗ loan h ∗
      optional_ref owned_error (Some FormatScenario.Lookup) v ∗ runtime after_first None }}.
  Proof.
    iIntros (Hclear) "Hfn Hapi Htake Hcls Hf Hx Hw".
    iPoseProof (wp_capture m runtime receiver unicode em owned_error client entry take c f h
      cls (repr_input h) saved w with "Hfn Hapi Htake Hcls [Hf Hx] Hw") as "H".
    { rewrite input_iff. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "($ & Hin & H)".
    iDestruct (input_iff f h with "Hin") as "[$ $]".
    iDestruct "H" as (e after Hrun) "H".
    apply (failed_message em cls (make h) saved w [] _ _ Hclear (first_attempt h))
      in Hrun as [-> ->].
    rewrite optional_ref_equiv. iExact "H".
  Qed.

  (* Even a filter that ignores the category cannot suppress the
     exception from repr. Delivery has not begun at this point. *)
  Theorem wp_before_filter client entry c category v level (f : format_arg) h :
    index_value v level -> 0 < level -> allowed wm WarnFormat category [] ->
    fntbl_entry client (impl_client_warning entry) -∗
    warning_api m runtime receiver unicode wm WarnFormat one entry -∗
    live_argument receiver c category -∗
    cstring_fraction f.1 f.2 (ascii "%R") -∗ loan h -∗ runtime [] None -∗
    WP warning_call client (c,v,f,[val_of_loc h]) {{ z,
      live_argument receiver c category ∗ cstring_fraction f.1 f.2 (ascii "%R") ∗ loan h ∗
      ⌜val_to_Z z i32 = Some (-1)⌝ ∗ runtime after_first (Some FormatScenario.Lookup) }}.
  Proof.
    iIntros (Hv Hl Hallow) "Hfn Hapi Hc Hf Hx Hw".
    iPoseProof (Proof.wp_warning m runtime receiver unicode wm client entry
      with "Hfn Hapi") as "Hclient".
    iPoseProof (FormatAlerts.wp_warning m runtime receiver unicode wm WarnFormat one client
      c v f [val_of_loc h] category level (repr_input h) [] Hv Hl Hallow
      with "Hclient Hc [Hf Hx] Hw") as "H".
    { rewrite input_iff. by iFrame. }
    iApply (wp_wand with "H"). iIntros (z) "($ & Hin & H)".
    iDestruct (input_iff f h with "Hin") as "[$ $]".
    iDestruct "H" as (out after Hrun) "H".
    apply (failed_warning wm WarnFormat category level (make h) [] _ _ (first_attempt h))
      in Hrun as [-> ->]. iExact "H".
  Qed.
End Callbacks.
