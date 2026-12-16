From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText Memory.
From SnakeEyes.CAPI Require Import Reference Ssize WideText Memory.
From SnakeEyes.CPython Require Import UCS4Api WideCharFrame WideCharCall WideCharCheck
  WideCharValidate WideCharFinish WideCharString.

Section Copy.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition wa_commit :=
    (□ ∀ w x s, ⌜string_view (strings model) w x s⌝ -∗ runtime w None -∗
      |==> ∃ after, ⌜allocate model Wide (terminated s) w (Returned tt) after⌝ ∗
        runtime after None)%I.

  Definition wa_discard :=
    (□ ∀ w mid s, ⌜allocate model Wide (terminated s) w (Returned tt) mid⌝ -∗
      ⌜existsb (Z.eqb 0) s = true⌝ -∗ runtime mid None -∗
      |==> ∃ after, ⌜discard model (terminated s) mid after⌝ ∗ runtime after None)%I.

  Definition wa_nomemory e :=
    (□ ∀ w x s, ⌜string_view (strings model) w x s⌝ -∗ runtime w None -∗
      WP Call (Val (wc_nomemory e)) [] {{ _,
        ∃ err after, ⌜allocate model Wide (terminated s) w (Raised err) after⌝ ∗
          runtime after (Some err) }})%I.

  Lemma wa_failure_slot p old (err : E) :
    count_slot p old -∗ count_result p old (Raised err).
  Proof. iIntros "Hslot". destruct old; last done. by iApply (output_layout with "Hslot"). Qed.

  (* On embedded NUL without a count slot, the body has already copied
     every unit and released the allocation before invoking the reporter.
     Record both transitions even though the client receives no block. *)
  Theorem wp_PyUnicode_AsWideCharString e links api :
    fntbl_entry api (wchar_export e true) -∗ wa_checks e -∗
    wc_classes model runtime receiver -∗ wc_rows model runtime receiver e links -∗
    wa_errors model runtime e true -∗ wa_services token e -∗ wa_commit -∗ wa_discard -∗
    wa_nomemory e -∗ ucs_failure model runtime EmbeddedNUL (wa_report e) -∗
    wide_copy_api model runtime receiver (token MemDomain) api.
  Proof.
    iIntros "#Hfn #Hcheck #Hclasses #Hrows #Herrors #Hservices #Hcommit #Hdiscard #Hoom #Hreport !>"
      (h p old obj w) "Hh Hslot Hw".
    iApply wp_fupd. iApply (wp_wchar_string_frame with "Hfn"). iIntros (f) "Hargs".
    iApply (wps_wa_validate with "Hcheck Hclasses Herrors Hargs Hh Hw"). iIntros "Hh".
    destruct obj as [x|]; last first.
    { iIntros (err after Hfail) "Hw". iModIntro. iFrame "Hh". iExists (Raised err), after.
      iDestruct (wa_failure_slot _ _ err with "Hslot") as "Hslot". iFrame.
      iSplit; last by iPureIntro; apply val_to_of_loc. iPureIntro. by exists err. }
    destruct (payload (strings model) w x) as [s|] eqn:Hs; last first.
    { iIntros (err after Hfail) "Hw". iModIntro. iFrame "Hh". iExists (Raised err), after.
      iDestruct (wa_failure_slot _ _ err with "Hslot") as "Hslot". iFrame.
      iSplit; last by iPureIntro; apply val_to_of_loc. iPureIntro. rewrite /copy Hs. by exists err. }
    iIntros "Hw Hargs". iDestruct "Hh" as "[%Hnz Hh]".
    iDestruct ("Hrows" $! h x w s with "[//] Hh Hw") as (path width) "[Hrow Hclose]".
    iAssert (⌜valid_text s⌝)%I as %Hvalid; first by iDestruct "Hrow" as "[[_ $] _]".
    have Hview : string_view (strings model) w x s by done.
    iAssert (⌜old = None -> p = NULL_loc⌝)%I as %Hnull.
    { destruct old; first by iPureIntro; discriminate.
      iDestruct "Hslot" as %->. done. }
    iApply (wps_wa_string with "Hservices Hargs Hrow Hslot"). iSplit.
    - iIntros "Hrow Hslot". iDestruct ("Hclose" with "Hrow") as "[Hh Hw]".
      iPoseProof ("Hoom" $! w x s with "[//] Hw") as "Hfail".
      iApply (wp_wand with "Hfail"). iIntros (r) "(%err & %after & %Hfail & Hw)".
      iModIntro. iSplitL "Hh"; first by iFrame. iExists (Raised err), after.
      iDestruct (wa_failure_slot _ _ err with "Hslot") as "Hslot". iFrame.
      iSplit; last by iPureIntro; apply val_to_of_loc. iPureIntro. rewrite /copy Hs.
      by exists (Raised err), after.
    - iIntros (d) "Hrow". iDestruct ("Hclose" with "Hrow") as "[Hh Hw]".
      rewrite /wa_finish. destruct (negb (present old) && existsb (Z.eqb 0) s)%bool eqn:Hreject.
      + destruct old as [old|]; first discriminate. simpl in Hreject.
        iMod ("Hcommit" $! w x s with "[//] Hw") as (mid Halloc) "Hw".
        iMod ("Hdiscard" $! w mid s with "[//] [//] Hw") as (dropped Hdrop) "Hw".
        iApply (wp_wand with "(Hreport Hw)"). iIntros (v) "(%err & %after & %Hfail & Hw)".
        iModIntro. iSplitL "Hh"; first by iFrame. iExists (Raised err), after. iFrame.
        iSplit; last first.
        { iSplit; last by iPureIntro; apply val_to_of_loc. by iPureIntro; apply Hnull. }
        iPureIntro. rewrite /copy Hs. exists (Returned tt), mid. split; first done.
        simpl. rewrite Hreject. exists dropped. split; first done. by exists err.
      + iIntros "Hslot Howned".
        iMod ("Hcommit" $! w x s with "[//] Hw") as (after Halloc) "Hw".
        iModIntro. iSplitL "Hh"; first by iFrame. iExists (Returned s), after.
        iSplit; last by destruct old; iFrame.
        iPureIntro. rewrite /copy Hs. exists (Returned tt), after. split; first done.
        by rewrite Hreject.
  Qed.
End Copy.
