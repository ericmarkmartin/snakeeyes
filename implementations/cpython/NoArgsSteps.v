From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair NativeRead
  NativeLocals NativeSteps NativeWrite NativeInitialize.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions.
From SnakeEyes.CPython Require Import VectorCallCode.

(* PyObject_CallNoArgs has an installed body. Only the thread state
   supplier and the internal vector dispatcher are external services.
   The latter accepts exactly the argument vector the wrapper builds. *)
Record noargs_sites := NoArgsSites {
  get_at : addr;
  vector_at : addr;
  thread_ptr : loc
}.

Definition wrapper c :=
  impl_PyObject_CallNoArgs (fn_loc (vector_at c)) (fn_loc (get_at c)).
Definition vector_values c p :=
  [val_of_loc (thread_ptr c); val_of_loc p; val_of_loc NULL_loc; i2v 0 u64; val_of_loc NULL_loc].

Section Services.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : noargs_sites.

  Inductive dispatch_import : addr -> list val -> W -> option Id -> service Id -> W -> Prop :=
  | GetThread w :
      dispatch_import (get_at c) [] w None (Immediate (val_of_loc (thread_ptr c)) None) w
  | DispatchVector w x :
      dispatch_import (vector_at c) (vector_values c (address_of ptr x)) w None (Invoke x []) w.

  Lemma get_effect w :
    serves dispatch_import (get_at c) [] w None (Immediate (val_of_loc (thread_ptr c)) None) w.
  Proof.
    intros s u. split; last by intros [-> ->]; constructor.
    intros H. by inversion H.
  Qed.

  Lemma vector_effect w x :
    serves dispatch_import (vector_at c) (vector_values c (address_of ptr x)) w None
      (Invoke x []) w.
  Proof.
    intros s u. split; last by intros [-> ->]; constructor.
    intros H. inversion H; subst.
    match goal with H : address_of ptr _ = address_of ptr _ |- _ =>
      by apply (different_objects ptr) in H; subst end.
  Qed.
End Services.

Definition wrapper_frame c a l := installed (wrapper c) [a] [l].
Definition zero_count := UnOp (CastOp (IntOp u64)) (IntOp i32) (Val (i2v 0 i32)).
Definition empty_arguments :=
  [Val (val_of_loc NULL_loc); zero_count; Val (val_of_loc NULL_loc)].
Definition vector_return c a l :=
  Return (Call (Val (fn_loc (vector_at c)))
    (parameter_load l :: parameter_load a :: empty_arguments)).
Definition thread_call c a l :=
  Assign Na1Ord PtrOp (Val (val_of_loc l)) (Call (Val (fn_loc (get_at c))) [])
    (vector_return c a l).

Lemma wrapper_start c a l σ :
  reduces (start (wrapper_frame c a l)) σ
    (to_rtstmt (wrapper_frame c a l) (thread_call c a l)) σ.
Proof.
  apply goto_code.
  cbn [wrapper_frame installed rf_fn subst_function f_init f_code].
  rewrite lookup_fmap. reflexivity.
Qed.

Definition save_thread c a l :=
  StmtCtx (AssignRCtx Na1Ord PtrOp (Val (val_of_loc l)) (vector_return c a l))
    (wrapper_frame c a l).
Definition vector_arg c (vs : list val) (es : list expr) :=
  ExprCtx (CallRCtx (val_of_loc (fn_loc (vector_at c))) vs (to_rtexpr <$> es)).
Definition return_to c a l K := StmtCtx ReturnCtx (wrapper_frame c a l) :: K.
Definition initialized c hs l := local_update hs l poison_ptr (val_of_loc (thread_ptr c)).

(* Read the thread pointer back from its local, load the callable
   from the argument slot and cast the argument count to size_t. The
   caller's context K is still present at the dispatch point. *)
Lemma wrapper_loaded {W Id : Type} (imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop)
    c (w : W) K p σ a l hs :
  local_pair σ a l p poison_ptr hs ->
  proceeds imports w None
    (plug (save_thread c a l :: K) (of_val (val_of_loc (thread_ptr c)))) (entry_state σ hs)
    (plug (return_to c a l K) (invoke_c (vector_at c) (vector_values c p)))
    (entry_state σ (initialized c hs l)).
Proof.
  intros Hslots.
  pose proof (local_written _ _ _ _ (thread_ptr c) _ Hslots) as Hwrite.
  destruct Hslots as (Ha & Hl & Hslots).
  destruct (allocated_pair _ _ _ _ _ _ Hslots) as [Hold _].
  destruct (allocated_pair _ _ _ _ _ _ (proj2 (proj2 Hwrite))) as [Ht Hp].
  pose (rf := wrapper_frame c a l).
  pose (ret := return_to c a l K).
  pose (t := val_of_loc (thread_ptr c)).
  pose (mid := entry_state σ (initialized c hs l)).
  refine (write_in _ _ _ K rf PtrOp l poison_ptr t (vector_return c a l)
    (entry_state σ hs) _ _ Hl _ (val_of_loc_n_length _ _) Hold _).
  { unfold poison_ptr, has_layout_val. by rewrite length_replicate. }
  refine (read_in _ _ _ (vector_arg c [] (parameter_load a :: empty_arguments) :: ret)
    l (thread_ptr c) 0 mid _ _ Hl Ht _).
  refine (read_in _ _ _ (vector_arg c [t] empty_arguments :: ret)
    a p 0 mid _ _ Ha Hp _).
  refine (DoStep _ _ _ (vector_arg c [t;val_of_loc p;val_of_loc NULL_loc]
      [Val (val_of_loc NULL_loc)] :: ret) _ _ _ _ _ _
    (cast_integer i32 u64 (i2v 0 i32) 0 (i2v 0 u64) mid eq_refl eq_refl) _).
  apply AtRest.
Qed.

Lemma wrapper_prefix {W Id : Type} (imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop)
    c (w : W) K p σ a l hs :
  σ.(st_fntbl) !! get_at c = None ->
  serves imports (get_at c) [] w None (Immediate (val_of_loc (thread_ptr c)) None) w ->
  local_pair σ a l p poison_ptr hs ->
  proceeds imports w None
    (plug K (start (wrapper_frame c a l))) (entry_state σ hs)
    (plug (return_to c a l K) (invoke_c (vector_at c) (vector_values c p)))
    (entry_state σ (initialized c hs l)).
Proof.
  intros Hget Heffect Hslots.
  refine (DoStep _ _ _ K _ _ _ _ _ _ (wrapper_start c a l (entry_state σ hs)) _).
  refine (DoImport _ _ _ (save_thread c a l :: K) _ _ (entry_state σ hs) _ _ _ Hget
    Heffect _).
  exact (wrapper_loaded _ _ _ _ _ _ _ _ _ Hslots).
Qed.

Lemma wrapper_steps {W Id : Type} (ptr : pointers Id) c (w : W) K p σ a l hs :
  σ.(st_fntbl) !! get_at c = None ->
  local_pair σ a l p poison_ptr hs ->
  proceeds (dispatch_import ptr c) w None
    (plug K (start (wrapper_frame c a l))) (entry_state σ hs)
    (plug (return_to c a l K) (invoke_c (vector_at c) (vector_values c p)))
    (entry_state σ (initialized c hs l)).
Proof.
  intros Hget Hslots. exact (wrapper_prefix _ c w K p σ a l hs Hget (get_effect ptr c w) Hslots).
Qed.
