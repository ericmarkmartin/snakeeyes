From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.CAPI Require Import Reference WideText.
From SnakeEyes.CPython Require Import WideCharFrame WideCharCall WideCharCheck WideCharValidate
  WideCharInto.

Section CallerBuffer.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_PyUnicode_AsWideChar e links api :
    fntbl_entry api (wchar_export e false) -∗ wa_checks e -∗
    wc_classes model runtime receiver -∗ wc_rows model runtime receiver e links -∗
    wa_errors model runtime e false -∗ wide_api model runtime receiver api.
  Proof.
    iIntros "#Hfn #Hcheck #Hclasses #Hrows #Herrors !>" (h p cv obj cap old w [Hcv Hcap])
      "Hh Htarget Hw".
    iApply (wp_wchar_frame _ _ _ _ _ _ _ Hcv with "Hfn"). iIntros (f) "Hargs".
    iApply (wps_wa_validate with "Hcheck Hclasses Herrors Hargs Hh Hw"). iIntros "Hh".
    destruct obj as [x|]; last first.
    { iIntros (err after Hfail) "Hw". iExists (Raised err). iSplit; first done.
      iFrame "Hh". iExists [], after. iFrame. iPureIntro. split; last done. by exists err. }
    destruct (payload (strings model) w x) as [s|] eqn:Hs; last first.
    { iIntros (err after Hfail) "Hw". iExists (Raised err). iSplit; first done.
      iFrame "Hh". iExists [], after. iFrame. iPureIntro. rewrite /as_wide Hs.
      split; last done. by exists err. }
    iIntros "Hw Hargs". iDestruct "Hh" as "[%Hnz Hh]".
    iDestruct ("Hrows" $! h x w s with "[//] Hh Hw") as (path width) "[Hrow Hclose]".
    iApply (wps_wa_into _ _ _ _ _ _ _ _ _ _ _ Hcap with "Hargs Hrow Htarget").
    iIntros (v Hv) "Hrow Htarget". iDestruct ("Hclose" with "Hrow") as "[Hh Hw]".
    iExists (Returned (wa_result cap old s)). iSplit; first done.
    iSplitL "Hh"; first by iFrame. iExists (wa_written cap old s), w. iFrame.
    iPureIntro. rewrite /as_wide Hs. by destruct old.
  Qed.
End CallerBuffer.
