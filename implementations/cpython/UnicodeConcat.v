From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import UnicodeJoinFrame UnicodeJoinMeasure UnicodeJoinRequest
  UnicodeConcatArguments UnicodeConcatFrame UnicodeConcatSelect UnicodeConcatGrow.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Concat.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uc_regular e p q Φ :=
    uj_measure (uc_common e) p q (Φ (val_of_loc NULL_loc))
      (λ n m, uc_output e p q n m Φ).

  Definition uc_request e p q Φ :=
    uc_args e p q (uc_select e p q (uc_regular e p q Φ) Φ) (Φ (val_of_loc NULL_loc)).

  (* Both singleton comparisons have failed. Either length overflow
     reports before allocation or the body measures both character
     limits and allocates one destination for the two payloads. *)
  Lemma wps_uc_regular e s p q Φ :
    uj_args s p q -∗ uj_temps s -∗ uc_regular e p q Φ -∗
    WPs Goto "#4" {{ uc_blocks e s, uc_post s Φ }}.
  Proof.
    iIntros "Hargs (Hr & Hz & Hl & Hmax) (%P & %n & %m & Hleft & Hright & HP & Hnext)".
    uj_jump. iApply (wps_uj_measure with "Hleft Hright Hargs Hl HP"). iSplit.
    - iIntros (Hover) "Hargs Hl HP". iSpecialize ("Hnext" with "HP").
      iEval (rewrite decide_True; last done) in "Hnext". uj_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (v) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iFrame "Hout". by iApply (uj_close with "Hargs [$Hr $Hz $Hl $Hmax]").
    - iIntros (Hfit) "Hargs Hmeasured Hk HP". iSpecialize ("Hnext" with "HP").
      iEval (rewrite decide_False; last lia) in "Hnext". uj_jump.
      by iApply (wps_uc_allocate _ _ _ _ _ _ _ Hfit
        with "Hargs Hz Hr Hmeasured Hk Hmax Hnext").
  Qed.

  Theorem wp_PyUnicode_Concat api e p q Φ :
    fntbl_entry api (uc_body e) -∗ fntbl_entry (uc_ensure e) (uc_ensure_body e) -∗
    uc_request e p q Φ -∗ WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hensure Hrequest".
    iApply (wp_uc_shortcuts with "Hapi Hensure Hrequest").
    iIntros (s) "Hargs Hs Hboth". by iApply (wps_uc_regular with "Hargs Hs Hboth").
  Qed.
End Concat.
