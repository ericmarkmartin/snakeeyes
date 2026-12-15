From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Recursion.
From SnakeEyes.Iris Require Import Contract Recursion.
From SnakeEyes.CAPI Require Import Unary Binary CString Recursion.
From SnakeEyes.CPython Require Import Thread RecursionCode RecursionBudget
  RecursionOverflow RecursionEnter.

Local Open Scope Z_scope.

Definition ordinary_budget n := -1 <= n <= max_int i32.

Lemma ordinary_decrement n :
  ordinary_budget n -> n ∈ i32 /\ n - 1 ∈ i32.
Proof.
  intros Hn. change (-1 <= n <= 2147483647) in Hn.
  split; [change (-2147483648 <= n <= 2147483647)|
    change (-2147483648 <= n - 1 <= 2147483647)]; lia.
Qed.

Section State.
  Context `{!refinedcG Σ, !ghost_mapG Σ Z unit} {W E : Type}.
  Variable γ : gname.
  Variable tls t : loc.
  Variable base : Z -> nat -> W -> option E -> iProp Σ.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable e : recursion_symbols.

  (* The interpreter data and its exception indicator belong to base.
     The C entry budget is separate from the Python frame limit. *)
  Definition recursion_state (s : call_state W) err : iProp Σ :=
    (thread_cell tls t ∗ ⌜ordinary_budget (c_left s)⌝ ∗ recursion_cells t (c_left s) 0 ∗
     outstanding γ (c_left s) ∗ base (py_limit s) (py_depth s) (call_data s) err)%I.

  Definition recursion_permit n : iProp Σ :=
    (⌜n < max_int i32⌝ ∗ permit γ n)%I.

  Lemma recursion_thread : ⊢ thread_access recursion_state tls t.
  Proof.
    iIntros "!>" (s err) "[$ Hrest]". iIntros "$". done.
  Qed.

  Definition overflow_result bytes limit depth w : iProp Σ :=
    (∃ err after, ⌜overflow bytes w err after⌝ ∗
       thread_cell tls t ∗ base limit depth after (Some err))%I.

  (* Only -1 enters the slow path under the ordinary budget invariant.
     At the formatting call the count has reached -2 and headroom is 1. *)
  Definition overflow_report : iProp Σ :=
    (□ ∀ msg q bytes limit depth w, ⌜location_string bytes⌝ -∗
       thread_cell tls t -∗ base limit depth w None -∗
       recursion_diagnostic e t msg q bytes (-2) (overflow_result bytes limit depth w))%I.

  Definition thread_enter : iProp Σ :=
    (□ ∀ msg q bytes s, ⌜location_string bytes⌝ -∗ cstring_fraction msg q bytes -∗
      recursion_state s None -∗
      WP call_pair (recursion_enter_t e) t msg {{ v, ∃ out,
        ⌜val_to_Z v i32 = Some (enter_status out)⌝ ∗ cstring_fraction msg q bytes ∗
        ∃ mid, ⌜enter_call overflow bytes s out mid⌝ ∗
          call_permit recursion_permit out mid ∗ recursion_state mid (pending_error out) }})%I.

  Definition thread_leave : iProp Σ :=
    (□ ∀ s err, recursion_permit (c_left s) -∗ recursion_state s err -∗
      WP call_ptr (recursion_leave_t e) t {{ _, recursion_state (leave_call s) err }})%I.

  Lemma wp_thread_enter :
    recursion_entries e -∗ overflow_report -∗ thread_enter.
  Proof.
    iIntros "#Hapi #Hdiag !>" (msg q bytes [limit depth n w] Hloc)
      "Hmsg (Htls & %Hbudget & Hcells & Hout & Hbase)".
    simpl in *. have [Hn Hdec] := ordinary_decrement n Hbudget.
    destruct (decide (n < 0)) as [Hneg|Hpos].
    - have -> : n = -1 by rewrite /ordinary_budget in Hbudget; lia.
      iPoseProof ("Hdiag" $! msg q bytes limit depth w with "[] Htls Hbase") as "Hready";
        first done.
      iPoseProof (wp__Py_EnterRecursiveCallTstate e t msg q bytes (-1)
        (overflow_result bytes limit depth w) ltac:(done) ltac:(done)
        with "Hapi Hready Hcells Hmsg") as "H".
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hcells & Hmsg & Hpost)".
      iDestruct "Hpost" as (err after Hfail) "[Htls Hbase]".
      iExists (Raised err). iFrame "Hmsg". iSplit; first done.
      iExists (CallState limit depth (-1) after). iSplit.
      { iPureIntro. by exists err, after. }
      by iFrame.
    - have Hroom : 0 <= n by lia.
      iMod (push_guard with "Hout") as "[Hout Hpermit]".
      iAssert (recursion_ready e t msg q bytes n (base limit depth w None))
        with "[Hbase]" as "Hready".
      { by rewrite /recursion_ready bool_decide_false. }
      iPoseProof (wp__Py_EnterRecursiveCallTstate _ _ _ _ _ _ _ Hn Hdec
        with "Hapi Hready Hcells Hmsg") as "H".
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hcells & Hmsg & Hbase)".
      rewrite bool_decide_false in Hv; last done.
      rewrite /recursion_next bool_decide_false; last done.
      iExists (Returned tt). iFrame "Hmsg". iSplit; first done.
      iExists (CallState limit depth (n - 1) w). iSplit.
      { iPureIntro. rewrite /enter_call /= (proj2 (Z.ltb_ge _ _) Hroom). done. }
      rewrite /call_permit /recursion_permit /recursion_state /=.
      iFrame. iPureIntro. rewrite /ordinary_budget in Hbudget |- *. lia.
  Qed.

  Lemma wp_thread_leave :
    fntbl_entry (recursion_leave_t e) impl__Py_LeaveRecursiveCallTstate -∗ thread_leave.
  Proof.
    iIntros "#Hapi !>" ([limit depth n w] err)
      "[%Hinc Hpermit] (Htls & %Hbudget & Hcells & Hout & Hbase)".
    simpl in *. iMod (pop_guard with "Hout Hpermit") as "Hout".
    have Hnext : ordinary_budget (n + 1) by rewrite /ordinary_budget in Hbudget |- *; lia.
    have [Hn _] := ordinary_decrement _ Hnext.
    iPoseProof (wp__Py_LeaveRecursiveCallTstate _ _ _ _ Hn with "Hapi Hcells") as "H".
    iApply (wp_wand with "H"). iIntros (r) "Hcells".
    rewrite /recursion_state /leave_call /shift_c /=. by iFrame.
  Qed.
End State.

Section Initialization.
  Context `{!refinedcG Σ, !ghost_mapG Σ Z unit} {W E : Type}.
  Variable tls t : loc.
  Variable base : Z -> nat -> W -> option E -> iProp Σ.

  Lemma init_recursion_state s err :
    ordinary_budget (c_left s) ->
    thread_cell tls t -∗ recursion_cells t (c_left s) 0 -∗
    base (py_limit s) (py_depth s) (call_data s) err ==∗
    ∃ name, recursion_state name tls t base s err.
  Proof.
    iIntros (Hbound) "Htls Hcells Hbase".
    iMod (begin_guards (c_left s)) as (name) "Hout".
    iModIntro. iExists name. by iFrame.
  Qed.
End Initialization.
