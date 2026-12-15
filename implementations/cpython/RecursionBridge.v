From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import CString.
From SnakeEyes.CPython Require Import RecursiveCall RecursionCode RecursionBudget
  RecursionOverflow RecursionEnter RecursionState.

Local Open Scope Z_scope.

(* Internal callers already have a thread pointer. A fixed-budget
   caller can use the borrowed diagnostic string itself as its leave
   token. The callee runs with one less unit of budget. *)
Section Bridge.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable check : effect W unit E.
  Variable runtime nested bare : W -> option E -> iProp Σ.
  Variable e : recursion_symbols.
  Variable t msg : loc.
  Variable q : Qp.
  Variable bytes : list Z.
  Variable n : Z.
  Local Notation token := (cstring_fraction msg q bytes).

  Hypothesis outer_form : forall w err, runtime w err ⊣⊢
    recursion_cells t n 0 ∗ token ∗ bare w err.
  Hypothesis inner_form : forall w err, nested w err ⊣⊢
    recursion_cells t (n - 1) 0 ∗ bare w err.

  Definition recursion_rejection : iProp Σ :=
    (if bool_decide (n < 0) then
       □ ∀ w, bare w None -∗ recursion_diagnostic e t msg q bytes (n - 1)
          (∃ err after, ⌜check w (Raised err) after⌝ ∗ bare after (Some err))
     else True)%I.

  Lemma budget_enter :
    ordinary_budget n ->
    (0 <= n -> forall w, check w (Returned tt) w) ->
    recursion_entries e -∗ recursion_rejection -∗
    recursion_enter check runtime nested token (recursion_enter_t e) t msg bytes.
  Proof.
    iIntros (Hbudget Hcheck) "#Hapi Hreport".
    have [Hn Hdec] := ordinary_decrement n Hbudget.
    rewrite /recursion_rejection.
    destruct (bool_decide (n < 0)) eqn:Hnegative.
    - iDestruct "Hreport" as "#Hreport".
      iIntros "!>" (w) "Hw". rewrite outer_form.
      iDestruct "Hw" as "(Hcells & Hmsg & Hbare)". iExists q. iFrame "Hmsg". iIntros "Hmsg".
      iPoseProof ("Hreport" with "Hbare") as "Hdiag".
      iPoseProof (wp__Py_EnterRecursiveCallTstate e t msg q bytes n
        (∃ err after, ⌜check w (Raised err) after⌝ ∗ bare after (Some err))%I Hn Hdec
        with "Hapi [Hdiag] Hcells Hmsg") as "H".
      { by rewrite /recursion_ready Hnegative. }
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hcells & Hmsg & Hpost)".
      rewrite Hnegative in Hv. rewrite /recursion_next Hnegative.
      iDestruct "Hpost" as (err after Hfail) "Hbare".
      iExists 1. iSplit; first done. simpl.
      iExists err, after. rewrite outer_form. by iFrame.
    - iClear "Hreport". iIntros "!>" (w) "Hw". rewrite outer_form.
      iDestruct "Hw" as "(Hcells & Hmsg & Hbare)". iExists q. iFrame "Hmsg". iIntros "Hmsg".
      iPoseProof (wp__Py_EnterRecursiveCallTstate e t msg q bytes n (bare w None) Hn Hdec
        with "Hapi [Hbare] Hcells Hmsg") as "H".
      { by rewrite /recursion_ready Hnegative. }
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hcells & Hmsg & Hbare)".
      rewrite Hnegative in Hv. rewrite /recursion_next Hnegative.
      iExists 0. iSplit; first done. simpl. iExists w. rewrite inner_form.
      iFrame. iPureIntro. apply Hcheck. apply bool_decide_eq_false in Hnegative. lia.
  Qed.

  Lemma budget_leave :
    ordinary_budget n ->
    fntbl_entry (recursion_leave_t e) impl__Py_LeaveRecursiveCallTstate -∗
    recursion_leave runtime nested token (recursion_leave_t e) t.
  Proof.
    iIntros (Hbudget) "#Hleave". iIntros "!>" (w err) "Hmsg Hnested".
    have [Hn _] := ordinary_decrement n Hbudget.
    have Hinc : n - 1 + 1 ∈ i32 by replace (n - 1 + 1) with n by lia.
    rewrite inner_form. iDestruct "Hnested" as "[Hcells Hbare]".
    iPoseProof (wp__Py_LeaveRecursiveCallTstate _ _ _ _ Hinc with "Hleave Hcells") as "H".
    iApply (wp_wand with "H"). iIntros (r) "Hcells". replace (n - 1 + 1) with n by lia.
    rewrite outer_form. by iFrame.
  Qed.
End Bridge.
