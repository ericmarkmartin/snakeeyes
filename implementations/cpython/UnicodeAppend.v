From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import ReserveCells TruthDispatch UnicodeJoinFrame UnicodeJoinMeasure
  UnicodeJoinRequest UnicodeJoinTyped UnicodeEmpty UnicodeAppendFrame UnicodeAppendClear
  UnicodeAppendArguments UnicodeAppendSelect UnicodeAppendTyped UnicodeAppendPair UnicodeAppendChoice.
Require SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Append.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q : iProp Σ) (Φ : val -> iProp Σ).

  Definition ua_regular e pv p q Φ :=
    uj_measure (ua_common e) p q (ua_cleanup e pv Φ) (λ n m, ua_choice e pv p q n m Φ).

  Definition ua_request e pv q Φ :=
    ua_args e pv q (λ p, ua_select e pv p q (λ r, ua_regular e pv r q Φ) Φ) Φ.

  Lemma wps_ua_regular e s pv p q Φ :
    ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_temps (ua_shared s) -∗
    ua_regular e pv p q Φ -∗
    WPs Goto "#4" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "Hside Hargs (Hr & Hz & Hl & Hmax) (%P & %n & %m & Hleft & Hright & HP & Hnext)".
    uj_jump. iApply (wps_uj_measure with "Hleft Hright Hargs Hl HP"). iSplit.
    - iIntros (Hover) "Hargs Hl HP". iSpecialize ("Hnext" with "HP").
      iEval (rewrite decide_True; last done) in "Hnext". uj_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (v) "(%old & Hslot & Hclear)".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply (wps_ua_error with "Hside [-Hslot Hclear] Hslot Hclear").
      by iApply (uj_close with "Hargs [$Hr $Hz $Hl $Hmax]").
    - iIntros (Hfit) "Hargs Hmeasured Hk HP". iSpecialize ("Hnext" with "HP").
      iEval (rewrite decide_False; last lia) in "Hnext". uj_jump.
      by iApply (wps_ua_choose _ _ _ _ _ _ _ _ Hfit
        with "Hside Hargs Hz Hr Hmeasured Hk Hmax Hnext").
  Qed.

  Theorem wp_PyUnicode_Append api e pv q Φ :
    fntbl_entry api (ua_body e) -∗ ua_request e pv q Φ -∗ WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hapi Hargs". iApply (wp_ua_shortcuts with "Hapi Hargs").
    iIntros (s p) "Hside Hargs Htemps Hregular".
    by iApply (wps_ua_regular with "Hside Hargs Htemps Hregular").
  Qed.

  Theorem wp_ua_regular api e rt pv p q P Q :
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    ua_pair_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    ua_text (ua_common e) p P -∗ ua_text (ua_common e) q P -∗
    valid_pointer P (empty_unicode rt) -∗ pointer_word pv p -∗ P -∗
    (pointer_word pv p -∗ P -∗ ua_regular e pv p q (λ _, Q)) -∗
    WP call_pair api pv q {{ _, Q }}.
  Proof.
    iIntros (Hleft Hright) "(Hapi & _ & Hempty) Hrt #Hx #Hy #Hz Hslot HP Hregular".
    iApply (wp_ua_pair _ _ _ _ _ _ _ (ua_regular e pv p q (λ _, Q))
      with "Hapi Hempty Hrt Hx Hy Hz Hslot HP [Hregular] []").
    - by rewrite !bool_decide_false.
    - iIntros (s) "Hside Hargs Htemps Hregular".
      by iApply (wps_ua_regular with "Hside Hargs Htemps Hregular").
  Qed.
End Append.
