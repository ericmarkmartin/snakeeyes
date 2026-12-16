From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair
  NativeLocals NativeRead NativeCondition.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage.

Local Open Scope string_scope.

Definition read_int l it := Deref Na1Ord (IntOp it) true (Val (val_of_loc l)).
Definition ds_test d :=
  BinOp (EqOp i32) PtrOp PtrOp (parameter_load (ds_function d)) (Val (val_of_loc NULL_loc)).
Definition ds_branch d :=
  IfS (IntOp i32) (Some "#1") (ds_test d) (Goto "#2") (Goto "#3").
Definition ds_first c d :=
  Assign Na1Ord PtrOp (Val (val_of_loc (ds_function d)))
    (Call (Val (fn_loc (lookup_at c))) [parameter_load (ds_callable d)]) (ds_branch d).

Definition ds_direct_inputs d :=
  [parameter_load (ds_callable d); parameter_load (ds_args d); read_int (ds_flags d) u64;
    parameter_load (ds_names d)].
Definition ds_check_inputs d :=
  [parameter_load (ds_thread d); parameter_load (ds_callable d);
    parameter_load (ds_reply d); Val (val_of_loc NULL_loc)].
Definition ds_check c d :=
  Return (Call (Val (fn_loc (check_at c))) (ds_check_inputs d)).
Definition ds_fast c d :=
  Assign Na1Ord PtrOp (Val (val_of_loc (ds_reply d)))
    (Call (parameter_load (ds_function d)) (ds_direct_inputs d)) (ds_check c d).

Definition ds_slow_inputs d :=
  [parameter_load (ds_thread d); parameter_load (ds_callable d); parameter_load (ds_args d);
    read_int (ds_count d) i64; parameter_load (ds_names d)].
Definition ds_tail c d :=
  Return (Call (Val (fn_loc (fallback_at c))) (ds_slow_inputs d)).
Definition ds_slow c d :=
  Assign Na1Ord (IntOp i64) (Val (val_of_loc (ds_count d)))
    (Call (Val (fn_loc (mask_at c))) [read_int (ds_flags d) u64]) (ds_tail c d).

(* Resolve labels in the actual function map after the argument and
   local-variable substitutions performed on entry. *)
Local Ltac dispatch_code :=
  apply goto_code;
  cbn [dispatch_frame installed rf_fn subst_function f_init f_code];
  rewrite lookup_fmap; reflexivity.

Lemma ds_start c d σ :
  reduces (start (dispatch_frame c d)) σ
    (to_rtstmt (dispatch_frame c d) (ds_first c d)) σ.
Proof. dispatch_code. Qed.

Lemma ds_skip c d σ :
  reduces (to_rtstmt (dispatch_frame c d) (Goto "#3")) σ
    (to_rtstmt (dispatch_frame c d) (Goto "#1")) σ.
Proof. dispatch_code. Qed.

Lemma ds_selected c d σ :
  reduces (to_rtstmt (dispatch_frame c d) (Goto "#1")) σ
    (to_rtstmt (dispatch_frame c d) (ds_fast c d)) σ.
Proof. dispatch_code. Qed.

Lemma ds_fallback c d σ :
  reduces (to_rtstmt (dispatch_frame c d) (Goto "#2")) σ
    (to_rtstmt (dispatch_frame c d) (ds_slow c d)) σ.
Proof. dispatch_code. Qed.

(* The saved context is different on the two routes. Only the fast
   path resumes with a store and an explicit result check. *)
Definition ds_return c d K := StmtCtx ReturnCtx (dispatch_frame c d) :: K.
Definition ds_assign c d ot l s K :=
  StmtCtx (AssignRCtx Na1Ord ot (Val (val_of_loc l)) s) (dispatch_frame c d) :: K.
Definition ds_receive c d K := ds_assign c d PtrOp (ds_reply d) (ds_check c d) K.
Definition ds_resume c d K (slot : option addr) :=
  match slot with Some _ => ds_receive c d K | None => ds_return c d K end.
Definition ds_compare c d K :=
  StmtCtx (IfSCtx (IntOp i32) (Some "#1") (Goto "#2") (Goto "#3")) (dispatch_frame c d) :: K.
