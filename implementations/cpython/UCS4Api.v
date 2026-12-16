From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.CAPI Require Import Binding Ssize WideText.
From SnakeEyes.CPython Require Import DiagnosticCall UCS4Code UCS4Entry UCS4Frame UCS4Room
  UCS4Short UCS4Worker.

Local Open Scope Z_scope.

Section Into.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition ucs_rows e links :=
    (□ ∀ h x s w, ⌜string_view (strings model) w x s⌝ -∗ receiver h x -∗ runtime w None -∗
      ∃ path width, ucs_row e links h path width s ∗
        (ucs_row e links h path width s -∗ receiver h x ∗ runtime w None))%I.

  Definition ucs_failure why op :=
    (□ ∀ w, runtime w None -∗ WP op {{ _,
      ∃ err after, ⌜fail model why w err after⌝ ∗ runtime after (Some err) }})%I.

  Definition ucs_errors e file bad :=
    (ucs_failure BadArgument (internal_error bad file (i2v 2536 i32)) ∗
     ucs_failure ShortBuffer (ucs_report e))%I.

  Lemma ucs_guard p cap old :
    target UCS4 p cap old [] -∗
    ⌜transfer_bad p cap = (negb (present old) || (cap <? 0))%bool⌝ ∗ □ wp_if_precond p.
  Proof.
    iIntros "Htarget".
    have Heq : bool_decide (cap < 0) = (cap <? 0)
      by destruct (Z.ltb_spec cap 0); case_bool_decide; try done; lia.
    rewrite /transfer_bad Heq.
    destruct old as [old|].
    - iDestruct "Htarget" as "[(%Hnz & _) Hbytes]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
      iSplit; last by iModIntro; iApply wp_if_precond_alloc.
      rewrite bool_decide_false; first done. intros ->. done.
    - iDestruct "Htarget" as %[-> _]. rewrite bool_decide_true; last done.
      iSplit; first done. iModIntro. iApply wp_if_precond_null.
  Qed.

  (* The exported guard precedes any read of the receiver. The general
     API therefore needs a source loan only for a usable destination. *)
  Theorem wp_ucs4_api e links api file bad core :
    fntbl_entry api (impl_PyUnicode_AsUCS4 file bad core) -∗
    fntbl_entry core (ucs_body e) -∗ ucs_rows e links -∗ ucs_errors e file bad -∗
    ucs4_api model runtime receiver api.
  Proof.
    iIntros "#Hfn #Hcore #Hrows [#Hbad #Hshort] !>" (h p cv fv x s cap flag old w
      [Hcv [z [Hfv ->]]] Hs) "Hh Htarget Hw".
    iAssert (⌜transfer_bad p cap = (negb (present old) || (cap <? 0))%bool⌝ ∗
      □ wp_if_precond p)%I as "#Hguard"; first by iApply (ucs_guard with "Htarget").
    iDestruct "Hguard" as "[%Hguard #Htest]".
    iApply (wp_PyUnicode_AsUCS4 _ _ _ _ _ _ _ _ _ _ _ Hcv Hfv with "Hfn Htest").
    rewrite /transfer_call. destruct (transfer_bad p cap) eqn:Hinvalid.
    - iApply (wp_wand with "(Hbad Hw)"). iIntros (r) "(%err & %after & %Hfail & Hw)".
      iFrame "Hh". iExists (Raised err), [], after. iFrame.
      iSplit; last by iPureIntro; apply val_to_of_loc.
      iPureIntro. rewrite /as_ucs4 -Hguard. split; last done. by exists err.
    - destruct old as [old|]; last discriminate.
      iDestruct ("Hrows" $! h x s w with "[//] Hh Hw") as (path width) "[Hrow Hclose]".
      iApply (wp_as_ucs4_into _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcv Hfv with "Hcore Hrow Htarget").
      iIntros "Hrow". iDestruct ("Hclose" with "Hrow") as "[Hh Hw]".
      destruct (cap <? character_count (required (bool_decide (z ≠ 0)) s)) eqn:Hsmall.
      + iApply (wp_wand with "(Hshort Hw)"). iIntros (r) "(%err & %after & %Hfail & Hw) Htarget".
        iFrame "Hh". iExists (Raised err), (short_write (bool_decide (z ≠ 0)) cap), after. iFrame.
        iSplit; last by iPureIntro; apply val_to_of_loc.
        iPureIntro. rewrite /as_ucs4 -Hguard Hsmall. split; last done. by exists err.
      + iIntros "Htarget". iAssert (⌜p.2 ≠ 0⌝)%I as %Hnz.
        { by iDestruct "Htarget" as "[[$ _] _]". }
        iFrame "Hh". iExists (Returned tt), (required (bool_decide (z ≠ 0)) s), w. iFrame.
        iSplit; last by iPureIntro; split; [apply val_to_of_loc|done].
        iPureIntro. by rewrite /as_ucs4 -Hguard Hsmall.
  Qed.
End Into.
