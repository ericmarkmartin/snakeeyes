From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativeSteps
  NativeLocals NativeCondition NativeCells NativePairWP NativeReturn.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions.
From SnakeEyes.CPython Require Import CheckCallFrame VectorServices ReplyLabels.

Local Open Scope string_scope.

(* These two pointers do not coexist on an ordinary return. On error
   the first is NULL and the second is the class of the exception. *)
Definition result_address {Id} (ptr : pointers Id) (r : api_result Id Id) :=
  match r with Returned x => address_of ptr x | Raised _ => NULL_loc end.
Definition tested_address {Id} (ptr : pointers Id) c (r : api_result Id Id) :=
  match r with Returned x => address_of ptr x | Raised _ => exception_class c end.
Definition is_null_reply {Id} (r : api_result Id Id) :=
  match r with Returned _ => false | Raised _ => true end.

Section Instructions.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable lookup_slot : W -> Id -> option addr.
  Variable w : W.
  Variable env : check_symbols.
  Variable a b l d : loc.
  Variable K : context.
  Variable σ : state.
  Local Notation rf := (reply_frame env a b l d).
  Local Notation code s := (plug K (to_rtstmt rf s)).
  Local Notation imports := (vector_service ptr c lookup_slot).
  Local Notation steps r := (proceeds imports w (pending r)).
  Local Notation branch ot join yes no :=
    (StmtCtx (IfSCtx ot join (Goto yes) (Goto no)) rf :: K).

  Lemma reply_decide r q τ :
    heap_loc_eq (result_address ptr r) NULL_loc σ.(st_heap) = Some (is_null_reply r) ->
    has_layout_loc l void* ->
    stack_bytes l (exit_value ptr r) 0 σ.(st_heap).(hs_heap) ->
    steps r (code (if is_null_reply r then Goto "#2" else Goto "#8")) σ q τ ->
    steps r (plug K (start rf)) σ q τ.
  Proof.
    intros Hnull Hl Hbytes Hnext.
    have Heq : exit_value ptr r = val_of_loc (result_address ptr r) by destruct r.
    rewrite Heq in Hbytes.
    pose (test := branch (IntOp i32) (Some "#1") "#2" "#8").
    refine (DoStep _ _ _ K _ _ _ _ _ _ (reply_start env a b l d σ) _).
    refine (read_in _ _ _ (ExprCtx (BinOpLCtx (EqOp i32) PtrOp PtrOp
      (of_val (val_of_loc NULL_loc))) :: test) l _ 0 σ _ _ Hl Hbytes _).
    refine (DoStep _ _ _ test _ _ _ _ _ _
      (compare_to_null _ _ σ Hnull) _).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (decide_branch rf (IntOp i32) (Some "#1")
      (i2v (bool_to_Z (is_null_reply r)) i32) (Goto "#2") (Goto "#8")
      (is_null_reply r) σ _) Hnext).
    by destruct (is_null_reply r).
  Qed.

  (* Both branches suspend at the same indicator call, in different
     evaluation contexts. The read may itself allocate stack frames. *)
  Definition indicator_context (r : api_result Id Id) :=
    match r with
    | Returned _ => branch PtrOp None "#9" "#13"
    | Raised _ =>
        ExprCtx (BinOpRCtx (EqOp i32) PtrOp PtrOp (val_of_loc NULL_loc)) ::
        branch (IntOp i32) None "#3" "#7"
    end.

  Lemma reply_ask r q τ :
    ck_occurred env = fn_loc (occurred_at c) ->
    has_layout_loc a void* ->
    stack_bytes a (val_of_loc (dispatch_thread c)) 0 σ.(st_heap).(hs_heap) ->
    steps r (plug (indicator_context r)
      (invoke_c (occurred_at c) [val_of_loc (dispatch_thread c)])) σ q τ ->
    steps r (code (if is_null_reply r then Goto "#2" else Goto "#8")) σ q τ.
  Proof.
    intros Henv Ha Hthread Hnext. destruct r as [x|e].
    - pose (test := branch PtrOp None "#9" "#13").
      refine (DoStep _ _ _ K _ _ _ _ _ _ (reply_value env a b l d σ c Henv) _).
      exact (read_in _ _ _ (call_argument (occurred_at c) test) a _ 0 σ _ _ Ha Hthread Hnext).
    - pose (test := branch (IntOp i32) None "#3" "#7").
      pose (right := ExprCtx (BinOpRCtx (EqOp i32) PtrOp PtrOp (val_of_loc NULL_loc)) :: test).
      refine (DoStep _ _ _ K _ _ _ _ _ _ (reply_fault env a b l d σ c Henv) _).
      refine (DoStep _ _ _ (ExprCtx (BinOpLCtx (EqOp i32) PtrOp PtrOp
        (to_rtexpr (read_indicator c a))) :: test) _ _ _ _ _ _
        (zero_pointer i32 (i2v 0 i32) σ eq_refl) _).
      exact (read_in _ _ _ (call_argument (occurred_at c) right) a _ 0 σ _ _ Ha Hthread Hnext).
  Qed.

  Lemma reply_checked r q τ :
    heap_state_loc_in_bounds (tested_address ptr c r) 0 σ.(st_heap) ->
    steps r (code (Goto "#1")) σ q τ ->
    steps r (plug (indicator_context r)
      (of_val (val_of_loc (current_type c (pending r))))) σ q τ.
  Proof.
    intros Hbound Hnext. destruct r as [x|e].
    - refine (DoStep _ _ _ K _ _ _ _ _ _ (decide_branch rf PtrOp None
        (val_of_loc NULL_loc) (Goto "#9") (Goto "#13") false σ _) _).
      + by rewrite /cast_to_bool val_to_of_loc /= heap_loc_eq_NULL_NULL.
      + exact (DoStep _ _ _ K _ _ _ _ _ _ (reply_good_value env a b l d σ) Hnext).
    - pose (test := branch (IntOp i32) None "#3" "#7").
      refine (DoStep _ _ _ test _ _ _ _ _ _
        (compare_pointers NULL_loc (exception_class c) false σ _) _).
      + rewrite heap_loc_eq_symmetric. by apply heap_loc_eq_alloc_NULL.
      + refine (DoStep _ _ _ K _ _ _ _ _ _ (decide_branch rf (IntOp i32) None
          (i2v 0 i32) (Goto "#3") (Goto "#7") false σ eq_refl) _).
        exact (DoStep _ _ _ K _ _ _ _ _ _ (reply_good_fault env a b l d σ) Hnext).
  Qed.

  Lemma reply_indicator r q τ :
    ck_occurred env = fn_loc (occurred_at c) ->
    σ.(st_fntbl) !! occurred_at c = None ->
    heap_state_loc_in_bounds (tested_address ptr c r) 0 σ.(st_heap) ->
    has_layout_loc a void* ->
    stack_bytes a (val_of_loc (dispatch_thread c)) 0 σ.(st_heap).(hs_heap) ->
    steps r (code (Goto "#1")) σ q τ ->
    steps r (code (if is_null_reply r then Goto "#2" else Goto "#8")) σ q τ.
  Proof.
    intros Henv Hfn Hbound Ha Hthread Hnext.
    refine (reply_ask r q τ Henv Ha Hthread _).
    refine (DoImport _ _ _ (indicator_context r) _ _ σ _ _ _ Hfn
      (occurred_effect ptr c lookup_slot w (pending r)) _).
    by apply reply_checked.
  Qed.

  Lemma reply_return r τ :
    has_layout_loc l void* ->
    stack_bytes l (exit_value ptr r) 0 σ.(st_heap).(hs_heap) ->
    released rf σ τ ->
    steps r (code (Goto "#1")) σ (plug K (of_val (exit_value ptr r))) τ.
  Proof.
    intros Hl Hr Hfree.
    have Heq : exit_value ptr r = val_of_loc (result_address ptr r) by destruct r.
    rewrite Heq in Hr |- *.
    refine (DoStep _ _ _ K _ _ _ _ _ _ (reply_result env a b l d σ) _).
    refine (read_in _ _ _ (StmtCtx ReturnCtx rf :: K) l _ 0 σ _ _ Hl Hr _).
    refine (DoStep _ _ _ K _ _ _ _ _ _
      (close_reduction rf (val_of_loc (result_address ptr r)) σ τ Hfree) _). apply AtRest.
  Qed.
End Instructions.
