From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells ReferenceWrappers ShortCircuit
  ByteArrayNewFinish ByteArrayConcatCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ac_test (d : loc) :=
  (((use{PtrOp} (Val d)) !={PtrOp, PtrOp, i32} (Val NULL_loc))
    &&{IntOp i32, IntOp i32, i32}
    ((use{PtrOp} ((!{PtrOp} (Val d)) at{struct_bytearrayobject} "ob_bytes"))
      !={PtrOp, PtrOp, i32} (Val NULL_loc)))%E.

Section Test.
  Context `{!refinedcG Σ}.

  (* Failure leaves the exact null representation returned by the
     constructor in the stack slot. The data member is never accessed. *)
  Lemma wps_ac_missing d v join yes no Q Φ :
    val_to_loc v = Some NULL_loc -> d ↦|void*| -∗
    (⌜has_layout_loc d void*⌝ -∗ d ↦ v -∗ WPs no {{ Q, Φ }}) -∗
    WPs (Val d <-{PtrOp} Val v;
      if{IntOp i32, join}: ac_test d then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hv) "Hd Hnext". iApply (wps_store _ _ _ PtrOp with "Hd");
      first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hd) "Hd". wps_bind. rewrite /ac_test. iApply wp_and_left.
    iApply wp_left_operand. iApply (wp_reference_load _ _ _ _ Hd Hv with "Hd"). iIntros "Hd".
    iApply (wp_reference_test _ _ _ Hv); first iApply wp_if_precond_null.
    rewrite bool_decide_false; last naive_solver. iApply wp_and_false. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    by iApply ("Hnext" with "[] Hd").
  Qed.

  Lemma wps_ac_present d p base join yes no Q Φ :
    p ≠ NULL_loc -> loc_in_bounds p 56 -∗ wp_if_precond base -∗
    d ↦|void*| -∗ pointer_word (p +ₗ 32) base -∗
    (pointer_word d p -∗ pointer_word (p +ₗ 32) base -∗
      WPs (if bool_decide (base ≠ NULL_loc) then yes else no) {{ Q, Φ }}) -∗
    WPs (Val d <-{PtrOp} Val p;
      if{IntOp i32, join}: ac_test d then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hp) "#Hb Htest Hd Hbase Hnext".
    iPoseProof (read_array_base d p base with "Hb") as "#Hread".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. rewrite /ac_test. iApply wp_and_left.
    iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_reference_test _ _ _ (val_to_of_loc p)).
    { iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hb"). lia. }
    rewrite (bool_decide_true _ Hp).
    iApply wp_and_true. iApply wp_left_operand.
    iApply ("Hread" with "[$Hd $Hbase]"); first done. iIntros "[Hd Hbase]".
    iApply (wp_reference_test _ _ _ (val_to_of_loc base) with "Htest").
    iSpecialize ("Hnext" with "Hd Hbase").
    destruct (bool_decide (base ≠ NULL_loc)).
    - iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      iApply (wps_if _ _ _ _ _ _ _ 1); done.
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      iApply (wps_if _ _ _ _ _ _ _ 0); done.
  Qed.
End Test.
