From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Iteration IteratorDispatch Search IterSearch.
From SnakeEyes.CAPI Require Import Unary Stack Reference Iteration Exception.
From SnakeEyes.CPython Require Import HashCondition IterSearchFrame IterSearchAdvance
  IterSearchCalls IterSearchCompare.

Local Open Scope string_scope.

Definition scan_null {E} (err : option E) : api_result (option bool) E :=
  match err with None => Returned None | Some e => Raised e end.

Section Step.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver cursor owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : scan_symbols.

  Definition scan_running f i q : iProp Σ :=
    (sc_it f ↦ val_of_loc i ∗ sc_item f ↦|void*| ∗
      sc_obj f ↦ val_of_loc q ∗ sc_cmp f ↦|it_layout i32|)%I.

  Lemma scan_next_empty it key w err after :
    next_call (advance_search protocol) (search_stop protocol) (clear_stop protocol)
      it w None err after ->
    search_step protocol it key w (scan_null err) after.
  Proof.
    intros Hnext. destruct err as [e|].
    - exists (Raised e), after. split; last done. by apply iterator_next_exact.
    - exists (Returned None), after. split; last done. by apply iterator_next_exact.
  Qed.

  Lemma wps_scan_probe mode f w err Φ :
    occurred_spec runtime class (sc_occurred env) -∗ indicator_safe runtime class -∗
    runtime w err -∗
    (runtime w (pending (scan_null err)) -∗
      WPs Goto (scan_step_label (scan_null err)) {{scan_blocks env mode f, Φ}}) -∗
    WPs Goto "#35" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros "#Hprobe #Hvalid Hw Hnext". scan_jump mode. wps_bind.
    iApply (wp_wand with "(Hprobe Hw)"). iIntros (v) "[%Hv Hw]".
    destruct err as [e|].
    - destruct Hv as [Hv Hnz].
      iDestruct ("Hvalid" with "Hw") as "[Hsafe Hw]".
      iApply (wps_if_ptr _ _ _ _ _ _ _ Hv with "Hsafe").
      rewrite bool_decide_true; last by intros Heq; rewrite Heq in Hnz.
      scan_jump mode. by iApply "Hnext".
    - iApply (wps_if_ptr _ _ _ _ _ _ _ Hv with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_false; last by intros H; apply H.
      scan_jump mode. scan_jump mode. by iApply "Hnext".
  Qed.

  Lemma wps_scan_step mode f i it q key w Φ :
    scan_layout f ->
    scan_next_calls protocol runtime cursor owned class env -∗
    scan_compare_calls protocol runtime receiver owned env -∗
    cursor i it -∗ receiver q key -∗ runtime w None -∗ scan_running f i q -∗
    (∀ out after, ⌜search_step protocol it key w out after⌝ -∗
      cursor i it -∗ receiver q key -∗ runtime after (pending out) -∗ scan_running f i q -∗
      WPs Goto (scan_step_label out) {{scan_blocks env mode f, Φ}}) -∗
    WPs Goto "#4" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros (Hl) "(#Hvalid & #Hlive & #Hnext & #Hprobe & #Hsafe) #Hcmp
      Hi Hq Hw (Hit & Ha & Hb & Hc) Hstep".
    have [_ [_ [_ [_ [_ [Hit _]]]]]] := Hl.
    scan_jump mode. wps_bind. iApply (wp_call_pointer _ _ _ _ Hit with "Hit"). iIntros "Hit".
    iDestruct ("Hvalid" with "Hi Hw") as "(%Hcheck & Hi & Hw)".
    iApply (wp_wand with "(Hnext [] Hi Hw)"); first done.
    iIntros (v) "[Hi Hresult]". iDestruct "Hresult" as (item err mid Hnext) "[Hr Hw]".
    destruct item as [x|].
    - destruct err as [e|]; first by destruct (next_error _ _ _ _ _ _ _ _ Hnext) as [Hbad _].
      iDestruct "Hr" as (r [Hv Hnz]) "Hr".
      iDestruct ("Hlive" with "Hr Hw") as "(#Hbounds & Hr & Hw)".
      iApply (wps_store_present _ _ _ _ _ _ _ _ Hv Hnz with "Hbounds Ha"). iIntros "Ha".
      scan_jump mode.
      iApply (wps_scan_compare _ _ _ _ _ _ _ _ _ _ _ _ _ Hl
        with "Hcmp Hr Hq Hw Ha Hb Hc").
      iIntros (out after Hcmp) "Hq Hw Ha Hb Hc".
      iApply ("Hstep" $! out after with "[] Hi Hq Hw [$Hit $Ha $Hb $Hc]").
      iPureIntro. exists (Returned (Some x)), mid. split; last done.
      by apply iterator_next_exact.
    - iDestruct "Hr" as %Hv. iApply (wps_store_absent _ _ _ _ _ _ _ Hv with "Ha").
      iIntros "Ha". iApply (wps_scan_probe with "Hprobe Hsafe Hw"). iIntros "Hw".
      iApply ("Hstep" $! (scan_null err) mid with "[] Hi Hq Hw [$Hit $Ha $Hb $Hc]").
      iPureIntro. by apply scan_next_empty.
  Qed.
End Step.
