From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack CString.
From SnakeEyes.CPython Require Import TypeChecks GCLinkControls RecursionCode
  RecursionBudget RecursionOverflow.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition recursion_next n := if bool_decide (n < 0) then n else n - 1.

Section Enter.
  Context `{!refinedcG Σ}.
  Variable e : recursion_symbols.

  Definition recursion_entries : iProp Σ :=
    (fntbl_entry (recursion_enter_t e)
       (impl__Py_EnterRecursiveCallTstate (recursion_slow e) (recursion_test e)) ∗
     fntbl_entry (recursion_test e) impl__Py_MakeRecCheck ∗
     fntbl_entry (recursion_slow e) (recursion_slow_body e))%I.

  Definition recursion_ready t msg q bytes n Q : iProp Σ :=
    (if bool_decide (n < 0)
     then recursion_diagnostic e t msg q bytes (n - 1) Q
     else Q)%I.

  (* The short-circuiting && turns the slow path's -1 into 1. With
     budget available even the diagnostic is unnecessary. *)
  Theorem wp__Py_EnterRecursiveCallTstate t msg q bytes n Q :
    n ∈ i32 -> n - 1 ∈ i32 ->
    recursion_entries -∗ recursion_ready t msg q bytes n Q -∗
    recursion_cells t n 0 -∗ cstring_fraction msg q bytes -∗
    WP call_pair (recursion_enter_t e) t msg {{ v,
      ⌜val_to_Z v i32 = Some (bool_to_Z (bool_decide (n < 0)))⌝ ∗
      recursion_cells t (recursion_next n) 0 ∗ cstring_fraction msg q bytes ∗ Q }}.
  Proof.
    iIntros (Hn Hdec) "(Hapi & Htest & Hslow) Hready Hcells Hmsg".
    iApply (wp_type_pair_named "tstate" "where" with "Hapi"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". rewrite /local_blocks /local_post.
    recursion_jump. wps_bind. iApply wp_and_left.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp__Py_MakeRecCheck _ _ _ _ Hdec with "Htest Hcells") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[%Hv Hcells]".
    rewrite /LogicalAnd /recursion_ready /recursion_next.
    destruct (bool_decide (n < 0)) eqn:Hneg.
    - apply bool_decide_eq_true in Hneg.
      iApply (wp_if_int _ _ _ _ _ 1); first done.
      set invoke := (Call (Val (recursion_slow e))
        [@{expr} use{PtrOp} (Val a); use{PtrOp} (Val b)])%E.
      wp_bind. subst invoke. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      have Hinc : n - 1 + 1 ∈ i32 by replace (n - 1 + 1) with n by lia.
      iPoseProof (wp__Py_CheckRecursiveCall e t msg q bytes (n - 1) Q ltac:(lia) Hinc
        with "Hslow Hready Hcells Hmsg") as "H".
      iApply (wp_wand with "H"). iIntros (r) "(%Hr & Hcells & Hmsg & HQ)".
      replace (n - 1 + 1) with n by lia.
      iApply (wp_if_int _ _ _ _ _ (-1)); first done.
      iApply @wp_value. iApply wps_return. by iFrame.
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Enter.
