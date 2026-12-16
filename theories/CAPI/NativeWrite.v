From caesium Require Import notation tactics.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeCells NativeBlocks NativeSteps.

Definition setting rf o ot l v s :=
  to_rtstmt rf (Assign o ot (Val (val_of_loc l)) (Val v) s).

Definition locked l old σ := heap_fmap (heap_upd l old (λ _, WSt)) σ.
Definition updated l old v σ :=
  heap_fmap (heap_upd l v (λ _, RSt 0%nat)) (locked l old σ).

Lemma write_first rf ot l old v s σ :
  has_layout_val v (ot_layout ot) ->
  heap_at l (ot_layout ot) old (λ lk, lk = RSt 0%nat) σ.(st_heap).(hs_heap) ->
  reduces (setting rf Na1Ord ot l v s) σ (setting rf Na2Ord ot l v s) (locked l old σ).
Proof.
  intros Hv Hold next τ. split.
  - intros H. apply runtime_stmt_inv in H. inv_stmt_step.
    match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
      rewrite val_to_of_loc in H end. simplify_eq.
    have Hvalue : old = v' by eapply heap_at_inj_val; [exact Hold|eassumption].
    subst v'. done.
  - intros [-> ->]. apply StmtStep.
    apply (AssignS Na1Ord _ _ _ _ _ l old); [apply val_to_of_loc|done|done].
Qed.

Lemma write_second rf ot l old v s σ :
  has_layout_val v (ot_layout ot) ->
  heap_at l (ot_layout ot) old (λ lk, lk = WSt) σ.(st_heap).(hs_heap) ->
  reduces (setting rf Na2Ord ot l v s) σ (to_rtstmt rf s)
    (heap_fmap (heap_upd l v (λ _, RSt 0%nat)) σ).
Proof.
  intros Hv Hold next τ. split.
  - intros H. apply runtime_stmt_inv in H. inv_stmt_step.
    match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
      rewrite val_to_of_loc in H end. simplify_eq. done.
  - intros [-> ->]. apply StmtStep.
    apply (AssignS Na2Ord _ _ _ _ _ l old); [apply val_to_of_loc|done|done].
Qed.

Lemma bytes_at_rest l ly v h :
  has_layout_loc l ly -> has_layout_val v ly -> stack_bytes l v 0 h ->
  heap_at l ly v (λ lk, lk = RSt 0%nat) h.
Proof.
  intros Hl Hv Hb. split.
  - destruct Hb as (i & H & _). by exists i.
  - split; first done. split; first done. by eapply bytes_lookup.
Qed.

Lemma bytes_locked l ly v h :
  has_layout_loc l ly -> has_layout_val v ly -> stack_bytes l v 0 h ->
  heap_at l ly v (λ lk, lk = WSt) (heap_upd l v (λ _, WSt) h).
Proof.
  intros Hl Hv (i & Hi & H). split; first by exists i.
  split; first done. split; first done. apply (cells_lookup_locked _ i WSt); [|done|done].
  intros p Hp. unfold heap_upd. rewrite heap_update_lookup_in_range // (H p Hp). done.
Qed.

Lemma cast_integer its itt v i v' σ :
  val_to_Z v its = Some i -> val_of_Z i itt (val_to_byte_prov v) = Some v' ->
  reduces (to_rtexpr (UnOp (CastOp (IntOp itt)) (IntOp its) (Val v))) σ (of_val v') σ.
Proof.
  intros Hi Hv next τ. split.
  - intros H. apply runtime_expr_inv in H. inv_expr_step.
    match goal with H : eval_un_op _ _ _ _ _ |- _ => inversion H; simplify_eq end. done.
  - intros [-> ->]. apply ExprStep, UnOpS. by econstructor.
Qed.

Lemma write_in {W Id : Type} imports (w : W) (err : option Id) K rf ot l old v s σ q τ :
  has_layout_loc l (ot_layout ot) -> has_layout_val old (ot_layout ot) ->
  has_layout_val v (ot_layout ot) ->
  stack_bytes l old 0 σ.(st_heap).(hs_heap) ->
  proceeds imports w err (plug K (to_rtstmt rf s)) (updated l old v σ) q τ ->
  proceeds imports w err (plug K (setting rf Na1Ord ot l v s)) σ q τ.
Proof.
  intros Hl Ho Hv Hb H.
  refine (DoStep _ _ _ K _ _ _ _ _ _ (write_first rf ot l old v s σ Hv
    (bytes_at_rest _ _ _ _ Hl Ho Hb)) _).
  exact (DoStep _ _ _ K _ _ _ _ _ _ (write_second rf ot l old v s (locked l old σ) Hv
    (bytes_locked _ _ _ _ Hl Ho Hb)) H).
Qed.
