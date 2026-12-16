From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch IntBranch.
From SnakeEyes.CPython Require Import Fields Probe TruthDispatch TypeChecks SetSize
  Payload IndexBounds GCHeader InitVar ObjectDropType SizeWord GCLinkFields ReserveCells ListNewCode
  ListFreelist TupleArrayFrame TuplePoolFields TupleFreeCode TuplePushFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition push_count_expr f :=
  (use{IntOp i32} (tuple_slot_expr (pf_lists f) (pf_index f) "numfree" (it_layout i32)))%E.

Definition push_guard e f :=
  ((((use{IntOp i64} (Val (pf_index f))) <{IntOp i64, IntOp i64, i32}
        (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 20 i32)))
     &&{IntOp i32, IntOp i32, i32} ((push_count_expr f) <{IntOp i32, IntOp i32, i32} (i2v 2000 i32)))
     &&{IntOp i32, IntOp i32, i32} ((push_count_expr f) ≥{IntOp i32, IntOp i32, i32} (i2v 0 i32))
     &&{IntOp i32, IntOp i32, i32} (type_test (push_exact e) (push_base e) (object_arg (pf_op f))))%E.

Definition push_allowed e j k t :=
  bool_decide (j < 20) && bool_decide (k < 2000) && bool_decide (0 ≤ k) &&
  same_type t (push_base e).

Section Guard.
  Context `{!refinedcG Σ}.

  Definition push_counter interp j k : iProp Σ :=
    if decide (j < 20) then signed_cell (tuple_count interp j) k else emp%I.

  Definition push_locals f interp j k : iProp Σ :=
    (pf_lists f ↦ val_of_loc (object_freelists interp) ∗
      number (pf_index f) j ∗ push_counter interp j k)%I.

  Lemma wp_push_count f interp j k (Φ : val -> iProp Σ) :
    has_layout_loc (pf_lists f) void* -> j < 20 ->
    loc_in_bounds interp (ly_size ListNewCode.struct__is) -∗
    push_locals f interp j k -∗
    (∀ v, ⌜val_to_Z v i32 = Some k⌝ -∗ push_locals f interp j k -∗ Φ v) -∗
    WP push_count_expr f {{ Φ }}.
  Proof.
    iIntros (Ha Hj) "#Hb (Ha & Hj & Hk) Hnext".
    rewrite /push_count_expr /push_locals /push_counter decide_True; last done.
    iAssert (loc_in_bounds (tuple_count interp j) 0) as "#Hkb".
    { iDestruct "Hk" as "(_ & %v & _ & Hm)". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    iPoseProof (read_tuple_slot _ (pf_index f) _ "numfree" (it_layout i32) j Ha ltac:(by eexists)
      with "Hb Hkb") as "#Hnum".
    iApply (wp_signed_cell with "Hnum [$Ha $Hj] Hk"). iIntros (v Hv) "[Ha Hj] Hk".
    by iApply ("Hnext" with "[] [$Ha $Hj $Hk]").
  Qed.

  (* Only a supported size looks up a counter. A disabled or full
     bucket returns without comparing the object's dynamic type. *)
  Lemma read_push_guard e f interp j k t P :
    has_layout_loc (pf_lists f) void* ->
    loc_in_bounds interp (ly_size ListNewCode.struct__is) -∗
    reads_flag P (type_test (push_exact e) (push_base e) (object_arg (pf_op f)))
      (same_type t (push_base e)) -∗
    reads_flag (push_locals f interp j k ∗ P) (push_guard e f) (push_allowed e j k t).
  Proof.
    iIntros (Ha) "#Hb #Htest". rewrite /push_guard /push_allowed.
    iApply flag_and; last first.
    { iIntros "!> _". iApply (flag_access with "[] Htest").
      iIntros "!> [H $]". by iIntros "$". }
    iApply flag_and; last first.
    { iIntros "!> %Hcond !>" (Φ) "[Hloc HP] Hnext".
      apply andb_true_iff in Hcond as [Hj _]. apply bool_decide_eq_true in Hj.
      iApply wp_left_operand. iApply (wp_push_count _ _ _ _ _ Ha Hj with "Hb Hloc").
      iIntros (v Hv) "Hloc".
      iApply (wp_int_ge _ _ _ k 0); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Hloc $HP]"). iPureIntro. rewrite i2v_bool_Some.
      do 2 f_equal. apply bool_decide_ext. lia. }
    iApply flag_and; last first.
    { iIntros "!> %Hj !>" (Φ) "[Hloc HP] Hnext". apply bool_decide_eq_true in Hj.
      iApply wp_left_operand. iApply (wp_push_count _ _ _ _ _ Ha Hj with "Hb Hloc").
      iIntros (v Hv) "Hloc".
      iApply (wp_int_lt _ _ _ k 2000); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Hloc $HP]"). by rewrite i2v_bool_Some. }
    iIntros "!>" (Φ) "((Ha & Hj & Hk) & HP) Hnext".
    iDestruct "Hj" as (v [Hj Hv]) "Hj".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hj Hv with "Hj"). iIntros "Hj".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 20 i64) 20); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ j 20); [done|done|]. iNext.
    iApply ("Hnext" with "[] [$HP $Ha $Hk Hj]"); first by rewrite i2v_bool_Some.
    by iExists v; iFrame.
  Qed.
End Guard.
