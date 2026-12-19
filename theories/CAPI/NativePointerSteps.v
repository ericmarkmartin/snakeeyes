From caesium Require Import notation tactics.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeSteps NativeCells.

Definition pointer_offset (bytes : val) e :=
  BinOp (PtrOffsetOp u8) (IntOp size_t) PtrOp (Val bytes) e.

Lemma compute_offset bytes n l σ :
  val_to_Z bytes size_t = Some n ->
  heap_state_loc_in_bounds (l +ₗ n) 0 σ.(st_heap) ->
  reduces (to_rtexpr (pointer_offset bytes (Val (val_of_loc l)))) σ
    (of_val (val_of_loc (l +ₗ n))) σ.
Proof.
  intros Hv Hb next τ.
  have Heq : (l offset{u8}ₗ n)%L = l +ₗ n.
  { unfold offset_loc. change (l +ₗ (1 * n) = l +ₗ n). by rewrite Z.mul_1_l. }
  split.
  - intros H. apply runtime_expr_inv in H. inv_expr_step.
    match goal with H : eval_bin_op _ _ _ _ _ _ _ |- _ => inversion H; simplify_eq end.
    match goal with H : val_to_loc (val_of_loc _) = _ |- _ => rewrite val_to_of_loc in H end.
    simplify_eq. by rewrite Heq.
  - intros [-> ->]. apply ExprStep, BinOpS.
    rewrite -Heq in Hb |- *. exact (PtrOffsetOpIP _ _ _ _ _ _ _ Hv (val_to_of_loc _) Hb).
Qed.

Lemma pointer_cast l σ :
  reduces (to_rtexpr (UnOp (CastOp PtrOp) PtrOp (Val (val_of_loc l)))) σ
    (of_val (val_of_loc l)) σ.
Proof.
  intros next τ. split.
  - intros H. apply runtime_expr_inv in H. inv_expr_step.
    match goal with H : eval_un_op _ _ _ _ _ |- _ => by inversion H end.
  - intros [-> ->]. apply ExprStep, UnOpS. by eapply CastOpPP, val_to_of_loc.
Qed.

Definition load_member a bytes :=
  Deref Na1Ord PtrOp true (pointer_offset bytes (Deref Na1Ord PtrOp true (Val (val_of_loc a)))).

Lemma read_member_in {W Id} imports (w : W) (err : option Id) K a l bytes n target σ q τ :
  val_to_Z bytes size_t = Some n ->
  has_layout_loc a void* -> stack_bytes a (val_of_loc l) 0 σ.(st_heap).(hs_heap) ->
  has_layout_loc (l +ₗ n) void* -> heap_state_loc_in_bounds (l +ₗ n) 0 σ.(st_heap) ->
  stack_bytes (l +ₗ n) (val_of_loc target) 0 σ.(st_heap).(hs_heap) ->
  proceeds imports w err (plug K (of_val (val_of_loc target))) σ q τ ->
  proceeds imports w err (plug K (to_rtexpr (load_member a bytes))) σ q τ.
Proof.
  intros Hv Ha Harg Hl Hb Hfield Hnext.
  pose (k := ExprCtx (DerefCtx Na1Ord PtrOp true) :: K).
  refine (read_in _ _ _ (ExprCtx (BinOpRCtx (PtrOffsetOp u8) (IntOp size_t) PtrOp bytes) :: k)
    _ _ _ σ _ _ Ha Harg _).
  refine (DoStep _ _ _ k _ _ _ _ _ _ (compute_offset bytes n l σ Hv Hb) _).
  exact (read_in _ _ _ K _ _ _ σ _ _ Hl Hfield Hnext).
Qed.
