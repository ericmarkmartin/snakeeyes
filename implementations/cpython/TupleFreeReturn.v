From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps ShortCircuit GCLinkFields ReserveCells
  RecursionBudget TupleFreeCode TupleFreeFrame TupleFreeBudget.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Lemma wps_no_trash P e rhs join yes no blocks Φ :
    reads_ptr P e NULL_loc -∗ P -∗ (P -∗ WPs no {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}:
      (e !={PtrOp, PtrOp, i32} NULL) &&{IntOp i32, IntOp i32, i32} rhs
      then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hread HP Hnext". wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
    rewrite bool_decide_false; last by intros H; apply H. iApply wp_and_false.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply "Hnext".
  Qed.

  (* The callback has finished with the tuple. Only the thread and
     private stack slots are needed to return from tupledealloc. *)
  Lemma wps_drop_return e f t b Φ :
    has_layout_loc (df_thread f) void* -> b ∈ i32 ->
    loc_in_bounds t (ly_size struct__ts) -∗
    df_thread f ↦ val_of_loc t -∗ df_op f ↦|void*| -∗ df_index f ↦|it_layout i64| -∗
    signed_cell (remaining_address t) (b-1) -∗ pointer_word (later_address t) NULL_loc -∗
    (signed_cell (remaining_address t) b -∗ pointer_word (later_address t) NULL_loc -∗ Φ VOID) -∗
    WPs Goto "#9" {{ drop_blocks e f, drop_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "#Ht Ha Hop Hi Hb Hqueue Hfinish".
    iPoseProof (read_local_member _ _ struct__ts "c_recursion_remaining" Ha ltac:(by eexists)
      with "Ht") as "#Hfield".
    iPoseProof (read_local_member _ _ struct__ts "delete_later" Ha ltac:(by eexists)
      with "Ht") as "#Hlater".
    iPoseProof (read_word _ _ _ NULL_loc with "Hlater") as "#Hcheck".
    drop_jump.
    iApply (wps_adjust_signed _ _ _ (b-1) AddOp ((b-1)+1) with "Hfield Ha Hb"); first done.
    { replace (b - 1 + 1) with b by lia. done. }
    replace (b - 1 + 1) with b by lia.
    iIntros "Ha Hb". iApply (wps_no_trash with "Hcheck [$Ha $Hqueue]").
    iIntros "[Ha Hqueue]".
    drop_jump. drop_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    drop_jump. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". iFrame "Ha Hop Hi".
    by iApply ("Hfinish" with "Hb Hqueue").
  Qed.
End Drop.
