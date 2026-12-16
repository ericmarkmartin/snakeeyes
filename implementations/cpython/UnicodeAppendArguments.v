From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen UCS4Allocate UCS4Start
  UnicodeJoinFrame UnicodeAppendFrame UnicodeAppendClear UnicodeAppendGuard UnicodeAppendReport.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Arguments.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (K : loc -> iProp Σ) (Φ : val -> iProp Σ).

  (* Retake the actual slot after reporting. The result may already be
     NULL if an earlier service consumed and cleared the reference. *)
  Definition ua_cleanup e pv Φ := (∃ p, pointer_word pv p ∗ ua_error e pv p Φ)%I.

  Definition ua_args e pv q K Φ :=
    (if bool_decide (pv = NULL_loc) then ua_report e MissingSlot (Φ VOID)
     else ∃ p P left right, pointer_word pv p ∗ ua_checks (ua_common e) p q P left right ∗ P ∗
       (pointer_word pv p -∗ P -∗
         if ua_rejected p q left right then ua_report e BadOperands (ua_cleanup e pv Φ)
         else K p))%I.

  Lemma wp_ua_null api e q Φ :
    fntbl_entry api (ua_body e) -∗ ua_report e MissingSlot (Φ VOID) -∗
    WP call_pair api NULL_loc q {{ Φ }}.
  Proof.
    iIntros "Hfn Hreport". iApply (wp_ua_frame with "Hfn").
    iIntros (s) "((Ha & Ht) & Hb & Hp & Htemps)".
    uj_jump. wps_bind. iApply wp_left_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_null_value_left _ _ (val_to_of_loc NULL_loc)).
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply (wps_ua_report e s MissingSlot with "Hreport"). iIntros "Hpost".
    iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_word with "Hb") as "Hb".
    uj_jump. iApply wps_return. by iFrame.
  Qed.

  Lemma wp_ua_load api e pv p q Φ :
    fntbl_entry api (ua_body e) -∗ pointer_word pv p -∗
    (∀ s, ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_temps (ua_shared s) -∗
      pointer_word pv p -∗
      WPs (if{IntOp i32, Some "#2"}: ua_invalid (ua_common e) (ua_shared s)
           then Goto "#26" else Goto "#30") {{ ua_blocks e s, ua_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hp Hnext". iApply (wp_ua_frame with "Hfn").
    iIntros (s) "((Ha & Ht) & Hb & Hleft & Htemps)".
    iAssert (loc_in_bounds pv 0) as "#Hbound".
    { iDestruct "Hp" as "[_ Hp]". by iApply heap_mapsto_loc_in_bounds_0. }
    uj_jump. wps_bind. iApply wp_left_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hbound"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    uj_jump. uj_jump. wps_bind. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply (wps_set_word with "Hleft"). iIntros "Hleft".
    by iApply ("Hnext" with "[$Ha $Ht] [$Hleft $Hb] Htemps Hp").
  Qed.

  Lemma wp_ua_arguments api e pv q K Φ :
    fntbl_entry api (ua_body e) -∗ ua_args e pv q K Φ -∗
    (∀ s p, ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_temps (ua_shared s) -∗ K p -∗
      WPs Goto "#2" {{ ua_blocks e s, ua_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hargs Hnext". rewrite /ua_args. case_bool_decide as Hz.
    { subst pv. by iApply (wp_ua_null with "Hfn Hargs"). }
    iDestruct "Hargs" as "(%p & %P & %left & %right & Hp & Hcheck & HP & Hafter)".
    iApply (wp_ua_load with "Hfn Hp"). iIntros (s) "Hside Hargs Htemps Hp".
    wps_bind. iApply (read_ua_invalid _ (ua_shared s) with "Hcheck [$Hargs $HP]").
    iIntros (v Hv) "[Hargs HP]". iSpecialize ("Hafter" with "Hp HP").
    destruct (ua_rejected p q left right).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_ua_report e s BadOperands with "Hafter").
      iIntros "(%r & Hr & Herror)". uj_jump.
      iApply (wps_ua_error with "Hside [Hargs Htemps] Hr Herror"). by iApply (uj_close with "Hargs Htemps").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      uj_jump. by iApply ("Hnext" with "Hside Hargs Htemps Hafter").
  Qed.
End Arguments.
