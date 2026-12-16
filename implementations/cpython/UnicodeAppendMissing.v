From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Binary Reference StringMutation.
From SnakeEyes.CPython Require Import ReserveCells UnicodeJoinFrame UnicodeAppendGuard
  UnicodeAppendReport UnicodeAppendArguments UnicodeAppendDiagnostic UnicodeAppendDrop.

Section Missing.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  (* The guard evaluates the right NULL test first. In that case the
     left object need only become accessible at the later release. *)
  Lemma ua_missing_args e pv q left K Φ :
    left = None ∨ q = NULL_loc ->
    ua_testable q -∗ strong_slot owned pv left -∗
    (strong_slot owned pv left -∗ ua_report e BadOperands (ua_cleanup e pv Φ)) -∗
    ua_args e pv q K Φ.
  Proof.
    iIntros (Hmissing) "Htest (%p & %Hpv & Hpv & Howned) Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hpv") as "#Hbound".
    iDestruct (loc_in_bounds_has_alloc_id with "Hbound") as %[k Hk].
    rewrite /ua_args bool_decide_false; last by intros ->.
    iAssert (⌜p = NULL_loc ∨ q = NULL_loc⌝)%I as %Hcase.
    { destruct Hmissing as [->|Hnull]; last by auto.
      iDestruct "Howned" as %Hv. rewrite val_to_of_loc in Hv. iPureIntro. left. by injection Hv as ->. }
    have Hbad : ua_either p q = true.
    { rewrite /ua_either. destruct Hcase as [Hp|Hq].
      - by rewrite (bool_decide_true (p = NULL_loc)) // orb_true_r.
      - by rewrite (bool_decide_true (q = NULL_loc)). }
    iExists p, emp%I, false, false. iSplitL "Hpv"; first by iFrame.
    iSplitL "Htest".
    { rewrite /ua_checks Hbad. iFrame "Htest". iSplit.
      - iIntros "!> %Hq". destruct Hcase as [->|]; last done.
        by rewrite /ua_testable bool_decide_true.
      - iSplit; by iIntros "!> %Hbad'". }
    iSplit; first done. iIntros "[_ Hp] _". rewrite /ua_rejected Hbad.
    iApply "Hnext". iExists p. by iFrame.
  Qed.

  Theorem wp_ua_missing api e d current typ pv q left w err :
    left = None ∨ q = NULL_loc ->
    fntbl_entry api (ua_body e) -∗ ua_testable q -∗
    ua_diagnostic runtime exception_type e BadOperands d current typ (fail model BadAppend) err -∗
    ua_release model runtime owned e -∗ strong_slot owned pv left -∗ runtime w err -∗
    WP call_pair api pv q {{ _, ∃ next after,
      ⌜clear model BadAppend left err w None (Some next) after⌝ ∗
      strong_slot owned pv None ∗ runtime after (Some next) }}.
  Proof.
    iIntros (Hcase) "Hfn Htest Hdiag Hrelease Hp Hw".
    iApply (wp_ua_arguments _ _ _ _ (λ _, False)%I with "Hfn [-]").
    - iApply (ua_missing_args _ _ _ _ _ _ Hcase with "Htest Hp"). iIntros "Hp".
      iApply (ua_report_from_thread with "Hdiag Hw"). iIntros (next mid Hstep) "Hw".
      iApply (ua_drop_slot with "Hrelease Hp Hw"). iIntros (after Hdrop) "Hp Hw".
      iExists next, after. iFrame. iPureIntro.
      split; first done. exists next, mid. by repeat split.
    - by iIntros (s p) "_ _ _ []".
  Qed.
End Missing.
