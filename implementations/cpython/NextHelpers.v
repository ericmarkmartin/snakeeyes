From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Exception Reference.
From SnakeEyes.CPython Require Import Probe ExceptionCode Thread Indicator
  Raised Clear ExceptionMatch NextError.

Record support_symbols := {
  support_tls : loc;
  support_given : loc;
  support_restore : loc;
  support_deps : restore_symbols;
}.

Section Support.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable owned : loc -> E -> iProp Σ.
  Variable is_stop : E -> bool.
  Variable release : option E -> E -> W -> W -> Prop.
  Variable env : next_symbols.
  Variable lib : support_symbols.

  Local Notation deps := (support_deps lib).
  Local Notation t := (next_state env).

  Definition next_entries : iProp Σ :=
    (fntbl_entry (next_type env) impl_Py_TYPE ∗
     fntbl_entry (next_get env) (impl__PyThreadState_GET (support_tls lib)) ∗
     fntbl_entry (next_occurred env) (impl__PyErr_Occurred (next_type env)) ∗
     fntbl_entry (next_matches env)
       (impl__PyErr_ExceptionMatches (support_given lib) (next_occurred env)) ∗
     fntbl_entry (next_clear env) (impl__PyErr_Clear (support_restore lib)) ∗
     fntbl_entry (support_restore lib) (restore_body deps) ∗
     fntbl_entry (restore_set deps) (impl__PyErr_SetRaisedException (restore_xdecref deps)))%I.

  (* Only this particular class test is needed by PyIter_Next. *)
  Definition given_stop : iProp Σ :=
    (□ ∀ w e, reads_flag (runtime w (Some e))
      (call_pair (support_given lib) (exception_type w e) (next_stop_type env)) (is_stop e))%I.

  Definition next_access : iProp Σ :=
    (thread_access runtime (support_tls lib) t ∗
     indicator_access runtime exception_type t ∗
     pending_access runtime owned t ∗ stop_access runtime env)%I.

  Lemma wp_match_stop :
    fntbl_entry (next_matches env)
      (impl__PyErr_ExceptionMatches (support_given lib) (next_occurred env)) -∗
    indicator_get runtime exception_type (next_occurred env) t -∗ given_stop -∗
    match_stop runtime is_stop env.
  Proof.
    iIntros "#Hmatch #Hcurrent #Hgiven !>" (w e). iIntros "!>" (Φ) "Hw HΦ".
    iApply (wp__PyErr_ExceptionMatches with "Hmatch Hcurrent Hw"). iIntros "Hw".
    iPoseProof ("Hgiven" $! w e) as "#Hcall". by iApply ("Hcall" with "Hw HΦ").
  Qed.

  Lemma wp_clear_stop :
    clear_at runtime (release None) (next_clear env) t -∗
    release_matched runtime is_stop (release None) env.
  Proof.
    iIntros "#Hclear !>" (w e _) "Hw". by iApply ("Hclear" with "Hw").
  Qed.

  Lemma wp_next_errors :
    next_entries -∗ next_access -∗ given_stop -∗
    decref_spec runtime owned (λ e err, release err e) (restore_xdecref deps) -∗
    next_errors runtime exception_type is_stop (release None) env.
  Proof.
    iIntros "(#Htype & #Hget & #Hcurrent & #Hmatch & #Hclear & #Hrestore & #Hset)
      (#Htls & #Hview & #Hpending & #Hstop) #Hgiven #Hdec".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iPoseProof (wp__PyErr_Occurred with "Hcurrent Htype Hview") as "#Hread".
    iPoseProof (wp_match_stop with "Hmatch Hread Hgiven") as "#Htest".
    iPoseProof (wp__PyErr_SetRaisedException _ _ release with "Hset Hpending Hdec") as "#Hreplace".
    iPoseProof (wp__PyErr_Clear with "Hclear Hrestore Hreplace") as "#Hreset".
    iPoseProof (wp_clear_stop with "Hreset") as "#Hmatched".
    by iFrame "#".
  Qed.

  Lemma wp_next_indicator api :
    fntbl_entry api (impl_PyErr_Occurred (next_occurred env) (next_get env)) -∗
    next_entries -∗ next_access -∗ occurred_spec runtime exception_type api.
  Proof.
    iIntros "#Hapi (#Htype & #Hget & #Hcurrent & _) (#Htls & #Hview & _)".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    by iApply (wp_PyErr_Occurred with "Hapi Hcurrent Htype Hthread Hview").
  Qed.
End Support.
