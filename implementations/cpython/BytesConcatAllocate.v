From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen ReferenceWrappers
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatDone
  ByteArrayConcatSum BytesConcatFrame BytesConcatPair BytesConcatDone BytesConcatOutput.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (n m : nat).

  Definition bc_request e s n m Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
      ac_length (ac_va s) (Z.of_nat n) -∗ ac_length (ac_vb s) (Z.of_nat m) -∗
      WP call_index (ac_from (bc_buffers e)) NULL_loc v {{ bc_space e s n m Φ }})%I.

  Lemma wps_bc_space e s n m Φ v :
    ac_a s ↦|void*| -∗ ac_b s ↦|void*| -∗ ac_result s ↦|void*| -∗
    bc_space e s n m Φ v -∗
    WPs (Val (ac_result s) <-{PtrOp} Val v;
      if{IntOp i32, Some "#5"}: (use{PtrOp} (Val (ac_result s))) !={PtrOp, PtrOp, i32} (Val NULL_loc)
      then Goto "#12" else Goto "#13") {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd [[-> Hdone]|(%p & -> & #Hbound & Hblock & Hfill)]";
      iApply (wps_store _ _ _ PtrOp with "Hd"); try apply val_of_loc_n_length;
      iIntros (Hd) "Hd"; wps_bind; iApply wp_left_operand;
      iApply (wp_ptr_local _ _ _ Hd with "Hd"); iIntros "Hd".
    - iApply (wp_reference_test _ _ _ (val_to_of_loc NULL_loc));
        first iApply wp_if_precond_null.
      rewrite bool_decide_false; last naive_solver.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. bc_copy_jump. bc_copy_jump.
      iApply (wps_bc_done _ _ (val_of_loc NULL_loc) with "[Ha Hb Hd] Hdone").
      iFrame. iPureIntro. split; first done. by rewrite val_to_of_loc.
    - iApply (wp_reference_test _ _ _ (val_to_of_loc p)).
      { iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hbound"). lia. }
      iDestruct (loc_in_bounds_has_alloc_id with "Hbound") as %[? Halloc].
      rewrite bool_decide_true; last by intros ->.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_bc_output with "Ha Hb [$Hd] Hbound Hblock Hfill").
  Qed.

  Lemma wps_bc_allocate e s n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    ac_a s ↦|void*| -∗ ac_b s ↦|void*| -∗ ac_result s ↦|void*| -∗
    ac_length (ac_va s) (Z.of_nat n) -∗ ac_length (ac_vb s) (Z.of_nat m) -∗
    bc_request e s n m Φ -∗
    WPs Goto "#4" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros (Hbound) "Ha Hb Hd Hleft Hright Hrequest". bc_copy_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value.
    iApply (wp_ac_plus _ _ _ _ _ Hbound with "Hleft Hright"). iIntros (v Hv) "Hleft Hright".
    iSpecialize ("Hrequest" $! v with "[] Hleft Hright"); first done.
    iApply (wp_wand with "Hrequest"). iIntros (r) "Hspace".
    by iApply (wps_bc_space with "Ha Hb Hd Hspace").
  Qed.
End Allocate.
