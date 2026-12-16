From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch BufferLayout.
From SnakeEyes.CPython Require Import Fields ReserveFields ReserveCells UCS4Widen
  ReferenceWrappers ByteArrayNewCode ByteArrayNewFrame ByteArrayNewFinish ByteArrayNewAllocate
  ByteArrayDrop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Data.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition array_drop_data e p Q :=
    (∃ base, loc_in_bounds p 56 ∗ pointer_cell (p +ₗ 32) base ∗ wp_if_precond base ∗
      (pointer_cell (p +ₗ 32) base -∗
       if decide (base = NULL_loc) then array_free e p Q
       else WP call_ptr (ad_mem e) base {{ _, array_free e p Q }}))%I.

  Lemma wps_array_drop_data e a p Q :
    pointer_word a p -∗ array_drop_data e p Q -∗
    WPs Goto "#1" {{ array_drop_blocks e a, λ _, a ↦|void*| ∗ Q }}.
  Proof.
    iIntros "Ha (%base & #Hp & Hdata & Htest & Hnext)".
    iDestruct "Hdata" as (v [Hl Hv]) "Hdata".
    iPoseProof (read_cursor a p) as "#Hread".
    iPoseProof (read_embedded _ _ p struct_bytearrayobject "ob_bytes" ltac:(by eexists)
      with "Hp Hread") as "#Hfield".
    array_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_load_pointer_field _ _ _ _ _ _ Hl Hv with "Hfield Ha Hdata").
    iIntros "Ha Hdata". iApply wp_right_operand. iApply wp_cast_int_null; first done. iNext.
    iApply (wp_reference_test _ _ _ Hv with "Htest").
    destruct (decide (base = NULL_loc)) as [Hnull|Hnz].
    - rewrite bool_decide_false; last naive_solver.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. array_new_jump.
      iApply (wps_array_free with "Ha"). iApply "Hnext". iExists v. by iFrame.
    - rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. array_new_jump.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Heq]]; last contradiction.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_array_base a p base with "Hp") as "#Hbase".
      iApply ("Hbase" with "[$Ha $Hdata]"); first done. iIntros "[Ha [%Halign Hdata]]".
      iSpecialize ("Hnext" with "[Hdata]"); first by iExists (val_of_loc base); iFrame.
      iApply (wp_wand with "Hnext"). iIntros (u) "Hfree".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_array_free with "Ha Hfree").
  Qed.
End Data.
