From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields Payload SizeDispatch Probe TypeChecks TruthDispatch
  ListExtend TupleSliceFrame.
Require SnakeEyes.CPython.TupleSliceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition cut_whole e t (n i j : Z) :=
  bool_decide (i = 0) && bool_decide (j = n) && same_type t (cut_class e).

Definition cut_start_test f :=
  BinOp (EqOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val (bf_low f)))%E
    (UnOp (CastOp (IntOp i64)) (IntOp i32) (Val (i2v 0 i32))).

Definition cut_end_test e f :=
  BinOp (EqOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val (bf_high f)))%E
     (size_call_expr (cut_size e) (bf_self f)).

Definition cut_type_test e f :=
  Call (Val (cut_exact e))
    [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val (bf_self f)))%E; Val (cut_class e)].

Definition cut_whole_test e f :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (LogicalAnd (IntOp i32) (IntOp i32) i32 (cut_start_test f) (cut_end_test e f))
    (cut_type_test e f).

Section Whole.
  Context `{!refinedcG Σ}.

  Definition cut_checks e :=
    (fntbl_entry (cut_size e) TupleSliceCode.impl_Py_SIZE ∗
     fntbl_entry (cut_type e) TupleSliceCode.impl_Py_TYPE ∗
     fntbl_entry (cut_exact e) (TupleSliceCode.impl_Py_IS_TYPE (cut_type e)))%I.

  Lemma read_cut_start f iv i :
    bounds_layout f -> val_to_Z iv i64 = Some i ->
    ⊢ reads_flag (bf_low f ↦ iv) (cut_start_test f) (bool_decide (i = 0)).
  Proof.
    intros [_ [Hb _]] Hi. iIntros "!>" (Φ) "Hb Hnext".
    rewrite /cut_start_test. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ i 0); [done|done|]. iNext.
    iApply ("Hnext" with "[] Hb"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_cut_end e f p jv n j :
    bounds_layout f -> val_to_Z jv i64 = Some j ->
    fntbl_entry (cut_size e) TupleSliceCode.impl_Py_SIZE -∗
    reads_flag (bf_self f ↦ val_of_loc p ∗ bf_high f ↦ jv ∗ var_size p n)
      (cut_end_test e f) (bool_decide (j = n)).
  Proof.
    intros [Ha [_ Hc]] Hj. iIntros "#Hsize !>" (Φ) "(Ha & Hc & Hn) Hnext".
    iPoseProof (read_Py_SIZE _ p n with "Hsize") as "#Hlen".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hlen") as "#Hcall".
    rewrite /cut_end_test. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hj with "Hc"). iIntros "Hc". iApply wp_right_operand.
    iApply ("Hcall" with "[$Ha $Hn]"). iIntros (u Hu) "[Ha Hn]".
    iApply (wp_int_eq _ _ _ j n); [done|done|]. iNext.
    iApply ("Hnext" with "[] [$Ha $Hc $Hn]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_cut_whole e f p t iv jv n i j R :
    bounds_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    cut_checks e -∗ valid_pointer R t -∗ valid_pointer R (cut_class e) -∗
    reads_flag (bounds_cells f p iv jv ∗ var_size p n ∗ object_type p t ∗ R)
      (cut_whole_test e f) (cut_whole e t n i j).
  Proof.
    iIntros (Hf Hi Hj) "(#Hsize & #Hget & #Hcheck) #Ht #Hclass".
    iApply flag_and.
    - iApply flag_and.
      + iPoseProof (read_cut_start _ _ _ Hf Hi) as "#Hstart".
        iApply (flag_access with "[] Hstart"). iIntros "!> ((Ha & $ & Hc) & Hn & Htype & HR)".
        iIntros "Hb". by iFrame.
      + iIntros "!>" (_).
        iPoseProof (read_cut_end e f p jv n j Hf Hj with "Hsize") as "#Hend".
        iApply (flag_access with "[] Hend"). iIntros "!> (($ & Hb & $) & $ & Htype & HR)".
        iIntros "(Ha & Hc & Hn)". by iFrame.
    - iIntros "!>" (_). destruct Hf as [Ha _].
      iPoseProof (read_extend_type _ _ _ p _ _ _ Ha with "Hget Hcheck Ht Hclass") as "#Hexact".
      iApply (flag_access with "[] Hexact"). iIntros "!> (($ & Hb & Hc) & Hn & $ & $)".
      iIntros "(Ha & Htype & HR)". by iFrame.
  Qed.
End Whole.
