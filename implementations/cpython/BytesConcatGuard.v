From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  ReserveCells UCS4Widen Increment CountWord TupleUnique ByteArrayConcatFrame BytesConcatFrame.
Require SnakeEyes.CPython.TupleNewCode SnakeEyes.CPython.ProtocolCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bc_exact e arg :=
  Call (Val (bc_is e)) [@{expr} UnOp (CastOp PtrOp) PtrOp arg; Val (bc_type e)].

Definition bc_unique e arg :=
  (BinOp (EqOp i32) (IntOp i64) (IntOp i64) (Call (Val (bc_count e)) [@{expr} UnOp (CastOp PtrOp) PtrOp arg])
    (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))%E.

Section Guard.
  Context `{!refinedcG Σ}.

  Definition bc_exact_read e p P exact :=
    reads_flag P (call_pair (bc_is e) p (bc_type e)) exact.

  Lemma bc_known_type e p t R :
    valid_pointer R t -∗ valid_pointer R (bc_type e) -∗
    fntbl_entry (ac_type (bc_buffers e)) ProtocolCode.impl_Py_TYPE -∗
    fntbl_entry (bc_is e) (ProtocolCode.impl_Py_IS_TYPE (ac_type (bc_buffers e))) -∗
    bc_exact_read e p (object_type p t ∗ R) (same_type t (bc_type e)).
  Proof. apply read_Py_IS_TYPE. Qed.

  Lemma read_bc_exact e arg p P R exact :
    reads_ptr P arg p -∗ bc_exact_read e p R exact -∗
    reads_flag (P ∗ R) (bc_exact e arg) exact.
  Proof.
    iIntros "#Hp #Htest !>" (Φ) "[HP HR] Hnext".
    rewrite /bc_exact. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "Hp") as "#Hcast".
    iApply ("Hcast" with "HP"). iIntros "HP".
    iApply @wp_value. iApply ("Htest" with "HR"). iIntros (v Hv) "HR".
    by iApply ("Hnext" with "[] [$HP $HR]").
  Qed.

  Lemma read_bc_unique e arg p P n :
    reads_ptr P arg p -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    reads_flag (P ∗ low_count p n ∗ upper_half p) (bc_unique e arg) (bool_decide (n = 1)).
  Proof.
    iIntros "#Hp #Hcount !>" (Φ) "[HP Hword] Hnext".
    rewrite /bc_unique. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "Hp") as "#Hcast".
    iApply ("Hcast" with "HP"). iIntros "HP".
    iPoseProof (read_Py_REFCNT _ p n with "Hcount") as "#Hread".
    iApply ("Hread" with "Hword"). iIntros (v Hv) "Hword".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 1); [done|done|]. iNext.
    iApply ("Hnext" with "[] [$HP $Hword]"). by rewrite i2v_bool_Some.
  Qed.

  Definition bc_if_unique e p n R exact :=
    (□ (⌜n = 1⌝ -∗ bc_exact_read e p R exact))%I.

  (* A shared or immortal left operand never calls Py_IS_TYPE here. *)
  Lemma read_bc_guard e (a : loc) pv p n R exact :
    fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    bc_if_unique e p n R exact -∗
    let arg := (use{PtrOp} (!{PtrOp} (Val a)))%E in
    reads_flag (pointer_word a pv ∗ pointer_word pv p ∗ low_count p n ∗ upper_half p ∗ R)
      (LogicalAnd (IntOp i32) (IntOp i32) i32 (bc_unique e arg) (bc_exact e arg))
      (bool_decide (n = 1) && exact).
  Proof.
    iIntros "#Hcount #Htest".
    iPoseProof (read_cursor a pv) as "#Hcur".
    iPoseProof (read_word _ _ _ p with "Hcur") as "#Harg".
    iApply flag_and.
    - iPoseProof (read_bc_unique _ _ _ _ n with "Harg Hcount") as "#Hread".
      iApply (flag_access with "[] Hread").
      + iIntros "!> (Ha & Hp & Hlo & Hhi & HR)". iSplitL "Ha Hp Hlo Hhi".
        * by iFrame.
        * iIntros "((Ha & Hp) & Hlo & Hhi)". by iFrame.
    - iIntros "!>" (Hn). apply bool_decide_eq_true_1 in Hn.
      iPoseProof ("Htest" with "[]") as "#Hcheck"; first done.
      iPoseProof (read_bc_exact with "Harg Hcheck") as "#Hread".
      iApply (flag_access with "[] Hread").
      iIntros "!> (Ha & Hp & Hlo & Hhi & HR)". iSplitL "Ha Hp HR"; first by iFrame.
      iIntros "((Ha & Hp) & HR)". by iFrame.
  Qed.
End Guard.
