From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ExceptionCode Thread Indicator DiagnosticInternal
  UnicodeJoinFrame UnicodeAppendReport.

Local Open Scope Z_scope.

Definition ua_exception {W E} (step : W -> E -> W -> Prop)
    (err : option E) (w : W) (next : E) (mid : W) :=
  match err with Some previous => next = previous ∧ mid = w | None => step w next mid end.

Section Diagnostic.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Implicit Types (R : iProp Σ) (step : W -> E -> W -> Prop).

  Definition ua_indicator api d current typ :=
    (fntbl_entry api (impl_PyErr_Occurred current (diag_get d)) ∗
      fntbl_entry current (impl__PyErr_Occurred typ) ∗ fntbl_entry typ impl_Py_TYPE ∗
      fntbl_entry (diag_get d) (impl__PyThreadState_GET (diag_tls d)) ∗
      thread_access runtime (diag_tls d) (diag_thread d) ∗
      indicator_access runtime exception_type (diag_thread d))%I.

  Definition ua_diagnostic e site d current typ step (err : option E) :=
    (ua_indicator (ua_occurred e) d current typ ∗
      match err with
      | Some _ => emp
      | None => diagnostic_entries d (ua_bad e) ∗ diagnostic_access runtime d ∗
          diagnostic_install runtime d (ua_file e) (ua_line site) step
      end)%I.

  (* If the indicator is occupied the old exception and world are
     returned unchanged. The empty case links the diagnostic formatter
     for the precise site selected by the operand checks. *)
  Theorem ua_report_from_thread e site d current typ step err w R :
    ua_diagnostic e site d current typ step err -∗ runtime w err -∗
    (∀ next mid, ⌜ua_exception step err w next mid⌝ -∗ runtime mid (Some next) -∗ R) -∗
    ua_report e site R.
  Proof.
    iIntros "[(Hapi & Hcurrent & Htype & Hget & Htls & #Hview) Hreport] Hw Hnext".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iPoseProof (wp__PyErr_Occurred with "Hcurrent Htype Hview") as "#Hread".
    iApply (wp_thread_forward with "Hapi Hthread Hw"). iIntros "Hw".
    iPoseProof ("Hread" $! w err) as "#Htest".
    iApply ("Htest" with "Hw"). iIntros "Hw".
    iExists (indicator_target exception_type w err). iSplit; first done.
    destruct err as [old|].
    - iDestruct (indicator_bounds with "Hview Hw") as "#Hbound".
      iDestruct (loc_in_bounds_has_alloc_id with "Hbound") as %[k Hk].
      change (indicator_target exception_type w (Some old)) with (exception_type w old).
      iSplitR; first by iApply wp_if_precond_alloc.
      rewrite bool_decide_false; last by intros Heq; rewrite Heq in Hk.
      by iApply ("Hnext" $! old w with "[] Hw").
    - iSplitR; first iApply wp_if_precond_null.
      rewrite bool_decide_true; last done.
      iDestruct "Hreport" as "(Hentries & Haccess & Hinstall)".
      iPoseProof (wp_internal_report _ _ _ _ (ua_line site) _ _ ltac:(destruct site; done)
        with "Hentries Haccess Hinstall Hw") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "(%next & %mid & %Hstep & Hw)".
      by iApply ("Hnext" $! next mid with "[] Hw").
  Qed.
End Diagnostic.
