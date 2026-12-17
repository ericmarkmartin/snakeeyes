From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeCells NativeRead NativePair
  NativeReturn NativeClosed NativeSegment NativeExtension NativeExecute NativeSpace NativeSubpath
  NativeTemporary NativeRuns.
From SnakeEyes.CPython Require Import VectorCount VectorCountCode.

Definition project_count e :=
  UnOp (CastOp (IntOp i64)) (IntOp u64) (BinOp AndOp (IntOp u64) (IntOp u64) e count_mask).

(* The operand is already loaded. The checked evaluator handles
   CPython's shifts, casts, complement and bitwise conjunction. *)
Lemma count_zero σ :
  advances (to_rtexpr (project_count (Val (i2v 0 u64)))) σ (of_val (i2v 0 i64)) σ.
Proof.
  refine (exact_segment _ _ (execute 16 [] (project_count (Val (i2v 0 u64))) σ)
    _ _ _ eq_refl). vm_compute. split; [|split]; reflexivity.
Qed.

Definition mask_frame l := entered_frame impl__PyVectorcall_NARGS [l].
Definition mask_read l := project_count (Deref Na1Ord (IntOp u64) true (Val (val_of_loc l))).
Definition mask_operands l : context :=
  [ExprCtx (BinOpLCtx AndOp (IntOp u64) (IntOp u64) (to_rtexpr count_mask));
   ExprCtx (UnOpCtx (CastOp (IntOp i64)) (IntOp u64)); StmtCtx ReturnCtx (mask_frame l)].

Lemma begin_mask l σ :
  reduces (entry_code impl__PyVectorcall_NARGS [l]) σ
    (to_rtstmt (mask_frame l) (Return (mask_read l))) σ.
Proof. apply goto_code. rewrite /entered_frame /install /= lookup_fmap lookup_insert. done. Qed.

Lemma zero_mask_path a σ i b :
  σ.(st_fntbl) !! a = Some impl__PyVectorcall_NARGS -> room σ i b ->
  native_path (invoke_c a [i2v 0 u64]) σ (i2v 0 i64)
    (entry_state σ (retired_word σ.(st_heap) i b)).
Proof.
  intros Hfn Hroom.
  destruct (temporary_word impl__PyVectorcall_NARGS (i2v 0 u64) σ i b eq_refl eq_refl Hroom)
    as (h & Hargs & Hbytes & Hfree).
  pose (l := slot i b). pose (mid := entry_state σ h).
  refine (PathStep _ _ _ _ _ _ (under_context [] _ _ _ _
    (enter_step a impl__PyVectorcall_NARGS [i2v 0 u64] σ [l] h Hfn eq_refl
      ltac:(repeat constructor) Hargs)) _).
  refine (path_reduction [] _ _ _ _ _ _ (begin_mask l mid) _).
  refine (path_read (mask_operands l) (IntOp u64) l (i2v 0 u64) 0 mid _ _
    eq_refl (proj1 (proj2 Hroom)) (mem_cast_id_int _ _ _ (i2v_bool_Some false u64)) Hbytes _).
  refine (path_segment [StmtCtx ReturnCtx (mask_frame l)] _ _ _ _ _ _ (count_zero mid) _).
  refine (PathStep _ _ _ _ _ _ _ (PathDone _ _)).
  by apply (closing_instruction (mask_frame l) (i2v 0 i64)).
Qed.
