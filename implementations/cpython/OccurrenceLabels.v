From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativeReturn
  NativePair NativeLocals NativePointerSteps.
From SnakeEyes.CPython Require Import ExceptionCode.

Local Open Scope string_scope.

Definition type_frame a := installed impl_Py_TYPE [a] [].
Definition occurrence_body at_type := impl__PyErr_Occurred (fn_loc at_type).
Definition occurrence_frame at_type a := installed (occurrence_body at_type) [a] [].
Definition pending_load a := load_member a (i2v 112 size_t).
Definition occurrence_test a :=
  IfS (IntOp i32) (Some "#1")
    (BinOp (EqOp i32) PtrOp PtrOp (pending_load a) (Val (val_of_loc NULL_loc)))
    (Goto "#2") (Goto "#3").
Definition cast_ptr e := UnOp (CastOp PtrOp) PtrOp e.
Definition occurrence_nested at_type a :=
  Return (cast_ptr (Call (Val (fn_loc at_type)) [cast_ptr (pending_load a)])).

Section Code.
  Variable at_type : addr.
  Variable a : loc.
  Variable σ : state.
  Local Notation rf := (occurrence_frame at_type a).
  Local Notation code s := (to_rtstmt rf s).

  Local Ltac indicator_code :=
    apply goto_code;
    cbn [type_frame occurrence_frame installed rf_fn subst_function f_init f_code];
    rewrite lookup_fmap; reflexivity.

  Lemma type_start :
    reduces (start (type_frame a)) σ
      (to_rtstmt (type_frame a) (Return (load_member a (i2v 8 size_t)))) σ.
  Proof. indicator_code. Qed.

  Lemma occurrence_start :
    reduces (start rf) σ (code (occurrence_test a)) σ.
  Proof. indicator_code. Qed.

  Lemma occurrence_none :
    reduces (code (Goto "#2")) σ (closing rf (val_of_loc NULL_loc)) σ.
  Proof. indicator_code. Qed.

  Lemma occurrence_some :
    reduces (code (Goto "#3")) σ (code (Goto "#1")) σ.
  Proof. indicator_code. Qed.

  Lemma occurrence_call :
    reduces (code (Goto "#1")) σ (code (occurrence_nested at_type a)) σ.
  Proof. indicator_code. Qed.
End Code.
