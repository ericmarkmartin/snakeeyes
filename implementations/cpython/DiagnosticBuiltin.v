From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors FormattedErrors.
From SnakeEyes.CAPI Require Import CString Errors.
From SnakeEyes.CPython Require Import Thread DiagnosticCode DiagnosticCall DiagnosticString DiagnosticServices.
From SnakeEyes.Examples.Errors Require Import Code Proof.

Definition bad_internal_bytes : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$>
    String.list_ascii_of_string "bad argument to internal function".

Section Builtin.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cell system message : loc.
  Local Notation model := (exceptions_api em).
  Local Notation cls := (builtin_class model BadInternalCall).
  Local Notation valid := (λ w, class_valid (exceptions model) w cls).

  (* Keep the global pointer, class loan and literal outside the inner
     runtime. They are consumed just once and restored on both paths. *)
  Definition bad_internal_state w err :=
    (⌜valid w⌝ ∗ error_symbol cell system ∗ receiver system cls ∗
      cstring message bad_internal_bytes ∗ runtime w err)%I.

  Definition bad_internal_model :=
    ∀ w err after, valid w ->
      set_string model cls bad_internal_bytes w err after ->
      set_builtin model BadInternalCall w err after ∧ valid after.

  Definition bad_internal_entries e api fn get tls :=
    (fntbl_entry api (impl_PyErr_BadInternalCall cell message fn get) ∗
     fntbl_entry get (impl__PyThreadState_GET tls) ∗ fntbl_entry fn (string_body e))%I.

  Theorem wp_PyErr_BadInternalCall e api fn get tls t :
    preserves_error_classes em -> bad_internal_model ->
    bad_internal_entries e api fn get tls -∗ thread_access runtime tls t -∗
    string_services em runtime receiver owned e t -∗
    builtin_spec model bad_internal_state BadInternalCall api.
  Proof.
    iIntros (Hkeep Hmodel) "(#Hapi & #Hget & #Hfn) #Htls #Hservices".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iIntros "!>" (w) "(%Hvalid & Hsymbol & Hclass & Htext & Hw)".
    rewrite /builtin_return.
    iApply (wp_bad_internal_thread runtime api get t cell system message fn w None
      with "Hapi Hthread Hw"). iIntros "Hw". iFrame "Hsymbol". iIntros "Hsymbol".
    iPoseProof (wp_install_text em runtime receiver owned e fn t system message cls
      bad_internal_bytes w Hkeep Hvalid with "Hfn Hservices Hclass Htext Hw") as "Hinstall".
    iApply (wp_wand with "Hinstall"). iIntros (u) "(Hclass & Htext & Hout)".
    iDestruct "Hout" as (err after Hout) "Hw".
    destruct (Hmodel _ _ _ Hvalid Hout) as [Hraise Hafter].
    iSplit; first done. iExists err, after. iSplit; first done. by iFrame.
  Qed.

  Theorem wp_client_bad_internal e client api fn get tls t :
    preserves_error_classes em -> bad_internal_model ->
    fntbl_entry client (impl_client_bad_internal api) -∗
    bad_internal_entries e api fn get tls -∗ thread_access runtime tls t -∗
    string_services em runtime receiver owned e t -∗
    builtin_spec model bad_internal_state BadInternalCall client.
  Proof.
    iIntros (Hkeep Hmodel) "Hclient Hapi Htls Hservices".
    iApply (wp_builtin _ _ BadInternalCall with "Hclient").
    by iApply (wp_PyErr_BadInternalCall with "Hapi Htls Hservices").
  Qed.
End Builtin.
