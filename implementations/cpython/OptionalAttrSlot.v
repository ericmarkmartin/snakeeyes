From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe IteratorChecks OptionalAttrCode.

Local Open Scope string_scope.

Section Slot.
  Context `{!refinedcG Σ}.

  (* The comparison is between function pointers. It needs no
     readable allocation at the entry point of either function. *)
  Lemma same_function P e target selected :
    reads_ptr P e (fn_loc target) -∗
    reads_flag P (BinOp (EqOp i32) PtrOp PtrOp e (Val (fn_loc selected)))
      (bool_decide (target = selected)).
  Proof.
    iIntros "#Hread !>" (Φ) "HP Hnext". iApply wp_left_operand.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (target = selected))) i32)).
    - intros σ result. split.
      + inversion 1; simplify_eq => //.
        revert select (val_to_loc _ = _). revert select (val_to_loc _ = _).
        rewrite !val_to_of_loc. intros [= <-] [= <-].
        revert select (heap_loc_eq _ _ _ = _). rewrite heap_loc_eq_functions. intros [= <-].
        revert select (val_of_Z _ _ _ = _). rewrite val_of_Z_bool. by intros [= <-].
      + intros ->. eapply CmpOpPP;
          [apply val_to_of_loc|apply val_to_of_loc|apply heap_loc_eq_functions|done|apply val_of_Z_bool].
    - iNext. iApply ("Hnext" with "[] HP"). by rewrite i2v_bool_Some.
  Qed.

  Definition getattro_slot t target :=
    ptr_field t OptionalAttrCode.struct__typeobject "tp_getattro" (fn_loc target).
  Definition getattro_from (a : loc) :=
    (use{PtrOp} ((use{PtrOp} (Val a)) at{OptionalAttrCode.struct__typeobject} "tp_getattro"))%E.

  Lemma read_getattro a t target :
    has_layout_loc a void* ->
    ⊢ reads_ptr (a ↦ val_of_loc t ∗ getattro_slot t target)
      (getattro_from a) (fn_loc target).
  Proof.
    intros Ha. iApply read_field; first by eexists. by iApply read_local.
  Qed.

  Lemma test_getattro a t target selected :
    has_layout_loc a void* ->
    ⊢ reads_flag (a ↦ val_of_loc t ∗ getattro_slot t target)
       (BinOp (EqOp i32) PtrOp PtrOp (getattro_from a) (Val (fn_loc selected)))
       (bool_decide (target = selected)).
  Proof. intros Ha. iApply same_function. by iApply read_getattro. Qed.
End Slot.
