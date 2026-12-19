From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativeRead
  NativeLocals NativeSteps NativeWrite NativeInitialize NativeCondition NativeArguments.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage
  DispatchLabels DispatchArguments.

Local Open Scope string_scope.

Definition slot_empty (slot : option addr) := if slot is Some _ then false else true.

Lemma slot_test slot h :
  heap_loc_eq (selected_slot slot) NULL_loc h = Some (slot_empty slot).
Proof.
  destruct slot.
  - apply heap_loc_eq_fnptr_NULL. done.
  - apply heap_loc_eq_NULL_NULL.
Qed.

Definition ds_destination c (slot : option addr) := default (fallback_at c) slot.
Definition ds_values_at c p (slot : option addr) :=
  match slot with Some _ => fast_values p | None => slow_values c p end.

Definition ds_mask c d K := ds_assign c d (IntOp i64) (ds_count d) (ds_tail c d) K.
Definition ds_invoke c p d K slot :=
  plug (ds_resume c d K slot) (invoke_c (ds_destination c slot) (ds_values_at c p slot)).
Definition ds_cut c p d K (slot : option addr) :=
  match slot with
  | Some _ => ds_invoke c p d K slot
  | None => plug (ds_mask c d K) (invoke_c (mask_at c) [i2v 0 u64])
  end.

Definition ds_lookup c d K :=
  ds_assign c d PtrOp (ds_function d) (ds_branch d) K.

Section Steps.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable lookup_slot : W -> Id -> option addr.
  Variable w : W.
  Variable x : Id.
  Variable d : dispatch_slots.
  Variable K : context.
  Local Notation imports := (vector_service ptr c lookup_slot).
  Local Notation steps := (proceeds imports w None).
  Local Notation rf := (dispatch_frame c d).
  Local Notation slot := (lookup_slot w x).
  Local Notation p := (address_of ptr x).

  Lemma dispatcher_request σ h q τ :
    dispatch_layout d -> vector_readable c p d h ->
    steps (plug (ds_lookup c d K) (invoke_c (lookup_at c) [val_of_loc p]))
      (entry_state σ h) q τ ->
    steps (plug K (start rf)) (entry_state σ h) q τ.
  Proof.
    intros (_ & Hp & _) Hvalues Hnext.
    destruct (ds_values _ _ _ _ Hvalues) as (_ & Hobj & _).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (ds_start c d (entry_state σ h)) _).
    exact (read_in _ _ _ (call_argument (lookup_at c) (ds_lookup c d K))
      (ds_callable d) p 0 (entry_state σ h) _ _ Hp Hobj Hnext).
  Qed.

  (* Receive the function pointer from lookup and compare its stored
     value to NULL. The choice is made before the Python callback. *)
  Lemma receive_slot σ h q τ :
    dispatch_layout d -> dispatch_inputs c p d slot h ->
    steps (plug K (to_rtstmt rf (if slot_empty slot then Goto "#2" else Goto "#3")))
      (entry_state σ (function_saved d slot h)) q τ ->
    steps (plug (ds_lookup c d K) (of_val (val_of_loc (selected_slot slot)))) (entry_state σ h) q τ.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & Hf)
      (_ & Hpoison & _ & Hfn & _) Hbranch.
    pose (mid := entry_state σ (function_saved d slot h)).
    pose (a := selected_slot slot).
    refine (write_in _ _ _ K rf PtrOp (ds_function d) poison_ptr (val_of_loc a)
      (ds_branch d) (entry_state σ h) _ _ Hf eq_refl (val_of_loc_n_length _ _) Hpoison _).
    refine (read_in _ _ _ (ExprCtx (BinOpLCtx (EqOp i32) PtrOp PtrOp
      (of_val (val_of_loc NULL_loc))) :: ds_compare c d K)
      (ds_function d) a 0 mid _ _ Hf Hfn _).
    refine (DoStep _ _ _ (ds_compare c d K) _ _ _ _ _ _
      (compare_to_null a _ mid (slot_test slot _)) _).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (decide_branch rf (IntOp i32) (Some "#1")
      (i2v (bool_to_Z (slot_empty slot)) i32) (Goto "#2") (Goto "#3")
      (slot_empty slot) mid _) Hbranch).
    by destruct (slot_empty slot).
  Qed.

  (* On the fallback branch stop before masking the count. The
     helper may run in the current table and leave new records. *)
  Theorem dispatcher_selected σ h :
    dispatch_layout d -> dispatch_inputs c p d slot h ->
    steps (plug (ds_lookup c d K) (of_val (val_of_loc (selected_slot slot)))) (entry_state σ h)
      (ds_cut c p d K slot) (entry_state σ (function_saved d slot h)).
  Proof.
    intros Hl Hinputs. apply (receive_slot _ _ _ _ Hl Hinputs).
    destruct Hinputs as (_ & _ & Ha & Hfn & _).
    destruct slot as [a|] eqn:Hslot.
    - pose (mid := entry_state σ (function_saved d (Some a) h)).
      refine (DoStep _ _ _ K _ _ _ _ _ _ (ds_skip c d mid) _).
      refine (DoStep _ _ _ K _ _ _ _ _ _ (ds_selected c d mid) _).
      have Hlayout := Hl. destruct Hlayout as (_ & _ & _ & _ & _ & _ & _ & Hf).
      refine (read_in _ _ _ (ExprCtx (CallLCtx (to_rtexpr <$> ds_direct_inputs d)) ::
        ds_receive c d K) (ds_function d) (fn_loc a) 0 mid _ _ Hf Hfn _).
      refine (load_arguments _ _ _ (ds_receive c d K) a mid _ _ _ _
        (fast_arguments _ _ _ _ Hl Ha) _). apply AtRest.
    - pose (first := function_saved d None h).
      pose (mid := entry_state σ first).
      pose (store := ds_assign c d (IntOp i64) (ds_count d) (ds_tail c d) K).
      refine (DoStep _ _ _ K _ _ _ _ _ _ (ds_fallback c d mid) _).
      have Hlayout := Hl. destruct Hlayout as (_ & _ & _ & Hflags & _ & _ & Hc & _).
      destruct (ds_values _ _ _ _ Ha) as (_ & _ & _ & Hraw & _).
      refine (read_value_in _ _ _ (call_argument (mask_at c) store) (IntOp u64)
        (ds_flags d) (i2v 0 u64) 0 mid _ _ eq_refl Hflags
        (mem_cast_id_int _ _ _ (i2v_bool_Some false u64)) Hraw _).
      apply AtRest.
  Qed.

  Lemma select_steps σ h q τ :
    σ.(st_fntbl) !! lookup_at c = None ->
    dispatch_layout d -> dispatch_inputs c p d slot h ->
    steps (plug K (to_rtstmt rf (if slot_empty slot then Goto "#2" else Goto "#3")))
      (entry_state σ (function_saved d slot h)) q τ ->
    steps (plug K (start rf)) (entry_state σ h) q τ.
  Proof.
    intros Hlookup Hl Hinputs Hnext.
    apply (dispatcher_request _ _ _ _ Hl (proj1 Hinputs)).
    refine (DoImport _ _ _ (ds_lookup c d K) _ _ (entry_state σ h) _ _ _ Hlookup
      (lookup_effect ptr c lookup_slot w x) _).
    exact (receive_slot _ _ _ _ Hl Hinputs Hnext).
  Qed.

  Theorem dispatcher_cut σ h :
    σ.(st_fntbl) !! lookup_at c = None ->
    dispatch_layout d -> dispatch_inputs c p d slot h ->
    steps (plug K (start rf)) (entry_state σ h)
      (ds_cut c p d K slot) (entry_state σ (function_saved d slot h)).
  Proof.
    intros Hlookup Hl Hinputs.
    apply (dispatcher_request _ _ _ _ Hl (proj1 Hinputs)).
    refine (DoImport _ _ _ (ds_lookup c d K) _ _ (entry_state σ h) _ _ _ Hlookup
      (lookup_effect ptr c lookup_slot w x) _).
    exact (dispatcher_selected _ _ Hl Hinputs).
  Qed.

  Lemma dispatcher_tail σ h current :
    dispatch_layout d -> dispatch_snapshot c p d None h current ->
    steps (plug (ds_mask c d K) (of_val (i2v 0 i64))) (entry_state σ current)
      (ds_invoke c p d K None) (entry_state σ (count_saved d current)).
  Proof.
    intros Hl (_ & _ & _ & _ & _ & Hslow).
    destruct (Hslow eq_refl) as (Hcount & Hargs & Hn).
    have Hlayout := Hl. destruct Hlayout as (_ & _ & _ & _ & _ & _ & Hc & _).
    refine (write_in _ _ _ K rf (IntOp i64) (ds_count d) poison_ptr (i2v 0 i64)
      (ds_tail c d) (entry_state σ current) _ _ Hc eq_refl eq_refl Hcount _).
    refine (load_arguments _ _ _ (ds_return c d K) (fallback_at c)
      (entry_state σ (count_saved d current)) _ _ _ _ (slow_arguments _ _ _ _ Hl Hargs Hn) _).
    apply AtRest.
  Qed.
End Steps.
