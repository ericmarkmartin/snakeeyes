From caesium Require Import notation tactics.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns.

Definition equal_to_null l :=
  BinOp (EqOp i32) PtrOp PtrOp (Val (val_of_loc l)) (Val (val_of_loc NULL_loc)).

Lemma compare_pointers l r b σ :
  heap_loc_eq l r σ.(st_heap) = Some b ->
  reduces (to_rtexpr (BinOp (EqOp i32) PtrOp PtrOp (Val (val_of_loc l)) (Val (val_of_loc r))))
    σ (of_val (i2v (bool_to_Z b) i32)) σ.
Proof.
  intros Hb next τ. split.
  - intros H. apply runtime_expr_inv in H. inv_expr_step.
    match goal with H : eval_bin_op _ _ _ _ _ _ _ |- _ => inversion H; simplify_eq end.
    repeat match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
        rewrite val_to_of_loc in H end. simplify_eq.
    match goal with H : val_of_Z _ _ None = _ |- _ => rewrite val_of_Z_bool in H end.
    by simplify_eq.
  - intros [-> ->]. apply ExprStep, BinOpS.
    exact (CmpOpPP _ _ σ l r _ (EqOp i32) b b i32 (val_to_of_loc _)
      (val_to_of_loc _) Hb eq_refl (val_of_Z_bool _ _)).
Qed.

Lemma compare_to_null l b σ :
  heap_loc_eq l NULL_loc σ.(st_heap) = Some b ->
  reduces (to_rtexpr (equal_to_null l)) σ (of_val (i2v (bool_to_Z b) i32)) σ.
Proof. apply compare_pointers. Qed.

Lemma zero_pointer it v σ :
  val_to_Z v it = Some 0 ->
  reduces (to_rtexpr (UnOp (CastOp PtrOp) (IntOp it) (Val v))) σ (of_val (val_of_loc NULL_loc)) σ.
Proof.
  intros Hv next τ.
  have Hbad : ¬ valid_ptr (ProvAlloc (val_to_byte_prov v), 0) σ.(st_heap).
  { intros H. by apply valid_ptr_in_allocation_range in H as [H _]. }
  split.
  - intros H. apply runtime_expr_inv in H. inv_expr_step.
    match goal with H : eval_un_op _ _ _ _ _ |- _ => inversion H; simplify_eq end.
    by rewrite bool_decide_false.
  - intros [-> ->]. apply ExprStep, UnOpS.
    econstructor; [exact Hv|done|done|]. by rewrite bool_decide_false.
Qed.

Lemma decide_branch rf ot join v yes no b σ :
  cast_to_bool ot v σ.(st_heap) = Some b ->
  reduces (to_rtstmt rf (IfS ot join (Val v) yes no)) σ
    (to_rtstmt rf (if b then yes else no)) σ.
Proof.
  intros Hb next τ. split.
  - intros H. apply runtime_stmt_inv in H. inv_stmt_step. done.
  - intros [-> ->]. apply StmtStep. by apply IfSS.
Qed.
