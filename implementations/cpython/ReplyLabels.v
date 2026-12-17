From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair NativeLocals.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions.
From SnakeEyes.CPython Require Import CheckCallFrame VectorServices.

Local Open Scope string_scope.

(* Labels reached from the two well-formed pairs of result and
   exception indicator in _Py_CheckFunctionResult. *)
Definition reply_frame env a b l d := installed (check_body env) [a;b;l;d] [].
Definition reply_first l :=
  IfS (IntOp i32) (Some "#1")
    (BinOp (EqOp i32) PtrOp PtrOp (parameter_load l) (Val (val_of_loc NULL_loc)))
    (Goto "#2") (Goto "#8").
Definition read_indicator c a :=
  Call (Val (fn_loc (occurred_at c))) [parameter_load a].
Definition reply_error c a :=
  IfS (IntOp i32) None
    (BinOp (EqOp i32) PtrOp PtrOp (UnOp (CastOp PtrOp) (IntOp i32) (Val (i2v 0 i32)))
      (read_indicator c a)) (Goto "#3") (Goto "#7").
Definition reply_success c a :=
  IfS PtrOp None (read_indicator c a) (Goto "#9") (Goto "#13").

Section Labels.
  Variable env : check_symbols.
  Variable a b l d : loc.
  Variable σ : state.
  Local Notation rf := (reply_frame env a b l d).
  Local Notation runs stmt := (to_rtstmt rf stmt).

  Local Ltac reply_code :=
    apply goto_code;
    cbn [reply_frame installed rf_fn subst_function f_init f_code];
    rewrite lookup_fmap; reflexivity.

  Lemma reply_start :
    reduces (start rf) σ (runs (reply_first l)) σ.
  Proof. reply_code. Qed.

  Lemma reply_fault c :
    ck_occurred env = fn_loc (occurred_at c) ->
    reduces (runs (Goto "#2")) σ (runs (reply_error c a)) σ.
  Proof. intros H. unfold reply_error, read_indicator. rewrite -H. reply_code. Qed.

  Lemma reply_value c :
    ck_occurred env = fn_loc (occurred_at c) ->
    reduces (runs (Goto "#8")) σ (runs (reply_success c a)) σ.
  Proof. intros H. unfold reply_success, read_indicator. rewrite -H. reply_code. Qed.

  Lemma reply_good_value :
    reduces (runs (Goto "#13")) σ (runs (Goto "#1")) σ.
  Proof. reply_code. Qed.

  Lemma reply_good_fault :
    reduces (runs (Goto "#7")) σ (runs (Goto "#1")) σ.
  Proof. reply_code. Qed.

  Lemma reply_result :
    reduces (runs (Goto "#1")) σ (runs (return_parameter l)) σ.
  Proof. reply_code. Qed.
End Labels.
