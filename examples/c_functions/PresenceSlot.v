From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Effects.
From SnakeEyes.CAPI Require Import CString.
From SnakeEyes.CPython Require Import Fields Probe TruthCode ReserveFields VectorFields
  RecursionBudget CheckCallFrame CheckCall MakeTpCallFrame MakeTpCallInvoke MakeTpCall
  MakeTpCallTuple MakeTpCallNoArgs MakeTpCallBudget.
From SnakeEyes.Examples.CFunctions Require Import PresenceName.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Module PresenceSlot.
  Section Slot.
    Context `{!refinedcG Σ} {W O E : Type}.
    Variable runtime nested bare : W -> option E -> iProp Σ.
    Variable owned : loc -> O -> iProp Σ.
    Variable e : mt_symbols.
    Variable thread rt : loc.
    Variable frac : Qp.
    Variable n : Z.
    Local Notation token := (cstring_fraction (mt_message e) frac mt_context).

    Hypothesis outer_form : forall w err, runtime w err ⊣⊢
      recursion_cells thread n 0 ∗ token ∗ bare w err.
    Hypothesis inner_form : forall w err, nested w err ⊣⊢
      recursion_cells thread (n - 1) 0 ∗ bare w err.

    Definition field cls fn := ptr_field cls struct__typeobject "tp_call" (pointer (Some fn)).

    (* The Python slot may change both headers. It receives the exact
       tuple pointer from the runtime and the decremented call budget.
       The caller only needs the pending exception and the count share
       for the temporary tuple after this invocation. *)
    Definition invoke p q t target cls flags fn share before err after :=
      (PresenceName.header p q t target cls flags -∗ field cls fn -∗
       mt_empty rt share -∗ nested before None -∗
       WP mt_callback fn q (empty_tuple rt) {{ v,
         ⌜v = val_of_loc NULL_loc⌝ ∗ mt_empty rt share ∗ nested after (Some err) }})%I.

    Lemma through vector a dealloc test guards checker class typ
        p q t target cls flags fn share before err after :
      0 <= n <= max_int i32 ->
      mt_entries e (vc_fallback vector) -∗ mt_tuple_entries e a rt dealloc test -∗
      mt_recursion_code e guards -∗ fntbl_entry (mt_check e) (check_body checker) -∗
      check_entries runtime class checker thread typ -∗ check_live runtime owned -∗
      field cls fn -∗ mt_empty rt share -∗
      invoke p q t target cls flags fn share before err after -∗
      PresenceName.header p q t target cls flags -∗
      PresenceName.fallback runtime thread vector q before err after.
    Proof.
      iIntros (Hn) "Hentry Htuple Hguard Hfn Hentries Hlive Hfield Hcount Hcall
        (%Hbits & Hp & Hslot & Hq & Hflags) Hw". iIntros (nv Hv).
      iPoseProof (mt_budget_available runtime nested bare owned e thread frac n
        outer_form inner_form guards checker class typ Hn
        with "Hguard Hfn Hentries Hlive") as "Hchecks".
      iApply (wp_mt_noargs (succeed tt) runtime nested owned token e thread rt share
        (vc_fallback vector) a dealloc test q cls fn nv before _ Hv
        with "Hentry Htuple Hchecks [$Hq $Hfield] Hcount Hw").
      iIntros "[Hq Hfield]".
      iApply (mt_raises runtime nested owned rt share q fn before err after).
      iIntros "Hcount Hw".
      iApply (wp_wand with "(Hcall [$Hp $Hslot $Hq $Hflags] Hfield Hcount Hw)"); first done.
      iIntros (v) "(-> & Hcount & Hinner)". iSplit; first done.
      iSplitL "Hcount"; first done. iSplitL "Hinner"; first done.
      iIntros "_ Houter". by iFrame.
    Qed.
  End Slot.
End PresenceSlot.
