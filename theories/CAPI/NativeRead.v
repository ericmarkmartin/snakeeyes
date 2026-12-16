From caesium Require Import notation tactics.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeCells.

Definition read_pointer o l := to_rtexpr (Deref o PtrOp true (Val (val_of_loc l))).

Lemma cell_at l p n h P :
  has_layout_loc l (ot_layout PtrOp) ->
  stack_bytes l (val_of_loc p) n h ->
  P (RSt n) ->
  heap_at l (ot_layout PtrOp) (val_of_loc p) P h.
Proof.
  intros Hl Hb HP. split.
  - destruct Hb as (aid & Hl' & _). by exists aid.
  - split; first done. split; first apply val_of_loc_n_length. by eapply bytes_lookup.
Qed.

Lemma read_pointer_first l p n σ :
  has_layout_loc l (ot_layout PtrOp) ->
  stack_bytes l (val_of_loc p) n σ.(st_heap).(hs_heap) ->
  reduces (read_pointer Na1Ord l) σ (read_pointer Na2Ord l)
    (heap_fmap (heap_upd l (val_of_loc p) take_read) σ).
Proof.
  intros Hl Hb next τ. split.
  - intros H. apply runtime_expr_inv in H. inv_expr_step.
    match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
      rewrite val_to_of_loc in H end. simplify_eq.
    have Hvalue : val_of_loc p = v' by eapply heap_at_inj_val;
      [eapply (cell_at _ _ _ _ (λ _, True) Hl Hb);done|eassumption].
    subst v'. done.
  - intros [-> ->]. apply ExprStep. apply (DerefS Na1Ord _ l PtrOp (val_of_loc p) σ true).
    + apply val_to_of_loc.
    + eapply cell_at; eauto.
Qed.

Lemma read_pointer_second l p n σ :
  has_layout_loc l (ot_layout PtrOp) ->
  stack_bytes l (val_of_loc p) (S n) σ.(st_heap).(hs_heap) ->
  reduces (read_pointer Na2Ord l) σ (of_val (val_of_loc p))
    (heap_fmap (heap_upd l (val_of_loc p) drop_read) σ).
Proof.
  intros Hl Hb next τ. split.
  - intros H. apply runtime_expr_inv in H. inv_expr_step.
    match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
      rewrite val_to_of_loc in H end. simplify_eq.
    have Hvalue : val_of_loc p = v' by eapply heap_at_inj_val;
      [eapply (cell_at _ _ _ _ (λ _, True) Hl Hb);done|eassumption].
    unfold end_expr. rewrite -Hvalue mem_cast_id_loc. done.
  - intros [-> ->].
    have H := DerefS Na2Ord (val_of_loc l) l PtrOp (val_of_loc p) σ true (val_to_of_loc l)
      (cell_at l p (S n) _ (λ lk, ∃ m, lk = RSt (S m)) Hl Hb ltac:(by exists n)).
    cbn beta iota zeta in H. rewrite mem_cast_id_loc in H. by apply ExprStep.
Qed.

Section Reads.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional W Id Id.
  Local Notation native := (caesium_participant ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation run e := (body_run p (inr (Running e))).

  Lemma run_load_pointer K l obj n σ w err out after :
    has_layout_loc l (ot_layout PtrOp) ->
    stack_bytes l (val_of_loc obj) n σ.(st_heap).(hs_heap) ->
    run (plug K (read_pointer Na1Ord l)) ((w,σ),err) out after <->
    run (plug K (of_val (val_of_loc obj))) ((w,σ),err) out after.
  Proof.
    intros Hl Hb. rewrite (run_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (read_pointer_first _ _ _ _ Hl Hb)).
    erewrite (run_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (read_pointer_second l obj n
      (heap_fmap (heap_upd l (val_of_loc obj) take_read) σ) Hl
      (bytes_read _ _ _ _ Hb))).
    destruct σ as [[h m] ft]. unfold heap_fmap. cbn [st_heap hs_heap hs_allocs st_fntbl].
    by rewrite (bytes_restore _ _ _ _ Hb).
  Qed.
End Reads.
