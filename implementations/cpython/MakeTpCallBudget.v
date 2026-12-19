From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import Reference CString.
From SnakeEyes.CPython Require Import RecursiveCall RecursionBudget RecursionOverflow
  RecursionEnter RecursionState RecursionBridge RecursionCode CheckCallFrame CheckCall
  ReserveFields MakeTpCallFrame MakeTpCallTuple MakeTpCallInvoke MakeTpCallNoArgs.

Local Open Scope Z_scope.

Section Budget.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime nested bare : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable e : mt_symbols.
  Variable t : loc.
  Variable q : Qp.
  Variable n : Z.
  Local Notation token := (cstring_fraction (mt_message e) q mt_context).

  Hypothesis outer_form : forall w err, runtime w err ⊣⊢
    recursion_cells t n 0 ∗ token ∗ bare w err.
  Hypothesis inner_form : forall w err, nested w err ⊣⊢
    recursion_cells t (n - 1) 0 ∗ bare w err.

  Definition mt_recursion_code g :=
    (⌜mt_enter e = recursion_enter_t g ∧ mt_leave e = recursion_leave_t g⌝ ∗
     recursion_entries g ∗
     fntbl_entry (recursion_leave_t g) impl__Py_LeaveRecursiveCallTstate)%I.

  (* Either a successful guard or a reported RecursionError. The
     general form does not require the guard to leave the world intact.
     The generated check only calls out on the overflow path. *)
  Lemma mt_budget_checks g (check : effect W unit E) :
    ordinary_budget n -> (0 <= n -> forall w, check w (Returned tt) w) ->
    mt_recursion_code g -∗
    recursion_rejection check bare g t (mt_message e) q mt_context n -∗
    check_spec runtime owned t (mt_check e) -∗
    mt_checks check runtime nested owned token e t.
  Proof.
    iIntros (Hbudget Hok) "(%Hmatch & Henter & Hleave) Hreport Hcheck".
    destruct Hmatch as [Henter Hleave]. rewrite /mt_checks Henter Hleave.
    iFrame "Hcheck". iSplitL "Henter Hreport".
    - by iApply (budget_enter check runtime nested bare g t (mt_message e) q mt_context n
        outer_form inner_form Hbudget Hok with "Henter Hreport").
    - by iApply (budget_leave runtime nested bare g t (mt_message e) q mt_context n
        outer_form inner_form Hbudget with "Hleave").
  Qed.

  (* The physical cells give a successful guard, including at n=0.
     The checker runs after restoring these cells, on the outer state. *)
  Lemma mt_budget_available g checker class typ :
    0 <= n <= max_int i32 ->
    mt_recursion_code g -∗ fntbl_entry (mt_check e) (check_body checker) -∗
    check_entries runtime class checker t typ -∗ check_live runtime owned -∗
    mt_checks (succeed tt) runtime nested owned token e t.
  Proof.
    iIntros (Hn) "Hguard Hfn Hentries Hlive".
    iApply (mt_budget_checks with "Hguard [] [Hfn Hentries Hlive]").
    - unfold ordinary_budget. lia.
    - intros. done.
    - rewrite /recursion_rejection (bool_decide_false (n < 0)); [done|lia].
    - by iApply (wp__Py_CheckFunctionResult with "Hfn Hentries Hlive").
  Qed.
End Budget.

Section Raised.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  (* For a callback returning canonical NULL we retain that stronger
     byte-level fact through both the release and the checker. *)
  Lemma mt_raises rt share p target w err after (Φ : val -> iProp Σ) :
    (mt_empty rt share -∗ nested w None -∗
      WP mt_callback target p (empty_tuple rt) {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
        mt_empty rt share ∗ nested after (Some err) ∗
        (mt_empty rt share -∗ runtime after (Some err) -∗ Φ v) }}) -∗
    mt_service (succeed tt) runtime nested owned rt share p target w Φ.
  Proof.
    iIntros "Hinvoke". iSplit.
    - iIntros (err' w' [Heq _]). discriminate.
    - iIntros (mid [_ ->]) "Hcount Hw".
      iApply (wp_wand with "(Hinvoke Hcount Hw)"). iIntros (v) "(-> & $ & Hw & Hnext)".
      iExists (Raised err), after. iSplitL "Hw".
      { iFrame. by iPureIntro; apply val_to_of_loc. }
      iIntros "Hcount [_ Hw]". by iApply ("Hnext" with "Hcount Hw").
  Qed.
End Raised.
