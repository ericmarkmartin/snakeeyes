From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed IntBranch.
From SnakeEyes.CPython Require Import ShortCircuit ReserveCells IntegerCell UCS4Widen
  ReferenceWrappers UnicodeSized BytesNewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bytes_singleton_test (a b : loc) :=
  ((BinOp (EqOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val b))
     (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))
     &&{IntOp i32, IntOp i32, i32} (BinOp (NeOp i32) PtrOp PtrOp (use{PtrOp} (Val a)) (Val NULL_loc)))%E.

Definition bytes_new_branch (n : Z) (p : loc) :=
  if bool_decide (n = 1 ∧ p ≠ NULL_loc) then "#12"
  else if bool_decide (n = 0) then "#10" else "#3".

Section Guard.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bytes_may_test n p :=
    (if bool_decide (n = 1) then wp_if_precond p else emp)%I.

  Lemma wp_bytes_singleton_test a b n p Φ :
    pointer_word a p -∗ integer_field b i64 n -∗ bytes_may_test n p -∗
    (pointer_word a p -∗ integer_field b i64 n -∗
      Φ (i2v (bool_to_Z (bool_decide (n = 1 ∧ p ≠ NULL_loc))) i32)) -∗
    WP bytes_singleton_test a b {{ Φ }}.
  Proof.
    iIntros "Ha Hb Htest Hnext". rewrite /bytes_singleton_test /bytes_may_test.
    iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ _ 1 _ Hv); first done. iNext.
    case_bool_decide as Hone.
    - iApply wp_and_true. iApply wp_left_operand.
      iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (wp_reference_test _ _ _ (val_to_of_loc p) with "Htest").
      destruct (decide (p ≠ NULL_loc)) as [Hnz|Hz].
      + rewrite !bool_decide_true; try done.
        iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
      + rewrite !bool_decide_false; try naive_solver.
        iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
    - iApply wp_and_false. rewrite bool_decide_false; last naive_solver.
      by iApply ("Hnext" with "Ha Hb").
  Qed.

  (* Negative sizes take the SystemError path before any pointer
     test. A non-null source and size one select the byte singleton.
     A null source and size one take the allocation path instead. *)
  Theorem wp_bytes_dispatch e api p v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry api (bytes_new_body e) -∗
    (if bool_decide (n < 0)
     then WP text_set (bn_set e) (bn_system e) (bn_negative_msg e) {{ _, Φ (val_of_loc NULL_loc) }}
     else bytes_may_test n p ∗
       ∀ a b c, pointer_word a p -∗ integer_field b i64 n -∗ c ↦|void*| -∗
         WPs Goto (bytes_new_branch n p) {{ bytes_new_blocks e a b c, bytes_new_post a b c Φ }}) -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hnext". iApply (wp_bytes_new_frame _ _ _ _ _ _ Hv with "Hfn").
    iIntros (a b c) "Ha Hb Hc". bytes_new_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (u Hu) "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ n 0); [done|done|]. iNext.
    case_bool_decide as Hneg.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. bytes_new_jump.
      wps_bind. iApply (wp_wand with "Hnext"). iIntros (r) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_word with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb". by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. bytes_new_jump.
      iDestruct "Hnext" as "[Htest Hnext]".
      bytes_new_jump. wps_bind.
      iApply (wp_bytes_singleton_test with "Ha Hb Htest"). iIntros "Ha Hb".
      rewrite /bytes_new_branch. case_bool_decide as Hone.
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hb Hc").
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done. bytes_new_jump.
        bytes_new_jump. wps_bind. iApply wp_left_operand.
        iApply (wp_read_integer with "Hb"). iIntros (x Hx) "Hb".
        iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
        iApply (wp_int_eq _ _ _ _ 0 _ Hx); first done. iNext.
        case_bool_decide as Hzero.
        * iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hb Hc").
        * iApply (wps_if _ _ _ _ _ _ _ 0); first done. bytes_new_jump.
          by iApply ("Hnext" with "Ha Hb Hc").
  Qed.
End Guard.
