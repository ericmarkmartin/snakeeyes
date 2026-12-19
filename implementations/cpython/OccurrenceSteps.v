From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeCells NativeSteps
  NativeCondition NativeStart NativeLocals NativePointerSteps NativePairWP NativeReturn.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions.
From SnakeEyes.CPython Require Import VectorServices PendingFields OccurrenceLabels.

Local Open Scope string_scope.

Definition occurrence_branch {Id} (err : option Id) := if err is Some _ then "#3" else "#2".
Definition class_return at_type a K :=
  ExprCtx (UnOpCtx (CastOp PtrOp) PtrOp) :: StmtCtx ReturnCtx (occurrence_frame at_type a) :: K.

Section Steps.
  Context {W Id : Type}.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable w : W.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable at_type : addr.
  Variable a : loc.
  Variable K : context.
  Variable σ : state.
  Local Notation rf := (occurrence_frame at_type a).
  Local Notation code s := (plug K (to_rtstmt rf s)).
  Local Notation steps err := (proceeds imports w err).

  Lemma test_pending err :
    pending_fields ptr c err σ.(st_heap) ->
    has_layout_loc a void* ->
    stack_bytes a (val_of_loc (dispatch_thread c)) 0 σ.(st_heap).(hs_heap) ->
    steps err (plug K (start rf)) σ (code (Goto (occurrence_branch err))) σ.
  Proof.
    intros [(Hl & Hb & Hf & _) Hmore] Ha Harg.
    pose (empty := if err is Some _ then false else true).
    have Hnull : heap_loc_eq (exception_pointer ptr err) NULL_loc σ.(st_heap) = Some empty.
    { destruct err as [e|]; last apply heap_loc_eq_NULL_NULL.
      exact (heap_loc_eq_alloc_NULL _ _ (proj1 Hmore)). }
    pose (test := StmtCtx (IfSCtx (IntOp i32) (Some "#1") (Goto "#2") (Goto "#3")) rf :: K).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (occurrence_start at_type a σ) _).
    refine (read_member_in _ _ _ (ExprCtx (BinOpLCtx (EqOp i32) PtrOp PtrOp
      (of_val (val_of_loc NULL_loc))) :: test) a (dispatch_thread c) (i2v 112 size_t)
      112 (exception_pointer ptr err) σ _ _ eq_refl Ha Harg Hl Hb Hf _).
    refine (DoStep _ _ _ test _ _ _ _ _ _ (compare_to_null _ _ _ Hnull) _).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (decide_branch rf (IntOp i32) (Some "#1")
      (i2v (bool_to_Z empty) i32) (Goto "#2") (Goto "#3") empty σ _) _).
    - by destruct err.
    - destruct err; apply AtRest.
  Qed.

  (* On a hit the generated code loads the same field a second
     time and casts that instance pointer before calling Py_TYPE. *)
  Lemma call_class e :
    pointer_field σ.(st_heap) (indicator_cell c) (address_of ptr e) ->
    has_layout_loc a void* ->
    stack_bytes a (val_of_loc (dispatch_thread c)) 0 σ.(st_heap).(hs_heap) ->
    steps (Some e) (code (Goto "#3")) σ
      (plug (class_return at_type a K) (invoke_c at_type [object_value ptr e])) σ.
  Proof.
    intros (Hl & Hb & Hf & _) Ha Harg.
    pose (args := call_argument at_type (class_return at_type a K)).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (occurrence_some at_type a σ) _).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (occurrence_call at_type a σ) _).
    refine (read_member_in _ _ _ (ExprCtx (UnOpCtx (CastOp PtrOp) PtrOp) :: args)
      a (dispatch_thread c) (i2v 112 size_t) 112 (address_of ptr e) σ _ _ eq_refl
      Ha Harg Hl Hb Hf _).
    refine (DoStep _ _ _ args _ _ _ _ _ _ (pointer_cast _ σ) _). apply AtRest.
  Qed.

  Lemma return_class e τ :
    released rf σ τ ->
    steps (Some e)
      (plug (class_return at_type a K) (of_val (val_of_loc (exception_class c)))) σ
      (plug K (of_val (val_of_loc (exception_class c)))) τ.
  Proof.
    intros Hfree.
    refine (DoStep _ _ _ (StmtCtx ReturnCtx rf :: K) _ _ _ _ _ _
      (pointer_cast _ σ) _).
    refine (DoStep _ _ _ K _ _ _ _ _ _
      (close_reduction rf (val_of_loc (exception_class c)) σ τ Hfree) _). apply AtRest.
  Qed.

  Lemma return_clear τ :
    released rf σ τ ->
    steps None (code (Goto "#2")) σ (plug K (of_val (val_of_loc NULL_loc))) τ.
  Proof.
    intros Hfree. refine (DoStep _ _ _ K _ _ _ _ _ _ (occurrence_none at_type a σ) _).
    refine (DoStep _ _ _ K _ _ _ _ _ _
      (close_reduction rf (val_of_loc NULL_loc) σ τ Hfree) _). apply AtRest.
  Qed.
End Steps.
