From caesium Require Import notation.
From SnakeEyes.Runtime Require Import NativeExamples.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeRead NativeStart NativePair.
From SnakeEyes.Examples.CFunctions Require Import Code CallbackBridge.

Definition parameter_load (b : loc) := Deref Na1Ord PtrOp true (Val (val_of_loc b)).
Definition return_parameter b := Return (parameter_load b).
Definition call_argument (a : addr) (K : context) :=
  ExprCtx (CallRCtx (val_of_loc (fn_loc a)) [] []) :: K.
Definition returning rf := [StmtCtx ReturnCtx rf].
Definition ignoring rf b := [StmtCtx (ExprSCtx (return_parameter b)) rf].

Lemma argument_value a K v :
  plug (call_argument a K) (of_val v) = plug K (invoke_c a [v]).
Proof. reflexivity. Qed.

Section Code.
  Variable syms : symbols.
  Local Notation echo := (method_body syms Echo).
  Local Notation relay := (method_body syms Relay).

  (* These lookups use the generated function maps, after substitution
     of the two run-time stack slots for their C parameter names. *)
  Lemma relay_start a b σ :
    reduces (entry_code relay [a;b]) σ
      (plug (call_argument (invoke_at syms) (returning (pair_frame relay a b)))
        (read_pointer Na1Ord b)) σ.
  Proof.
    refine (goto_code (pair_frame relay a b) relay.(f_init)
      (Return (Call (Val (fn_loc (invoke_at syms))) [parameter_load b])) σ _).
    cbn [pair_frame entered_frame rf_fn install subst_function f_code].
    rewrite lookup_fmap. reflexivity.
  Qed.

  Lemma echo_start a b σ :
    reduces (entry_code echo [a;b]) σ
      (plug (call_argument (increment_at syms) (ignoring (pair_frame echo a b) b))
        (read_pointer Na1Ord b)) σ.
  Proof.
    refine (goto_code (pair_frame echo a b) echo.(f_init)
      (ExprS (Call (Val (fn_loc (increment_at syms))) [parameter_load b])
        (return_parameter b)) σ _).
    cbn [pair_frame entered_frame rf_fn install subst_function f_code].
    rewrite lookup_fmap. reflexivity.
  Qed.

  Lemma echo_reload a b σ :
    reduces (plug (ignoring (pair_frame echo a b) b) (of_val VOID)) σ
      (plug (returning (pair_frame echo a b)) (read_pointer Na1Ord b)) σ.
  Proof.
    exact (sequence_code (pair_frame echo a b) VOID (return_parameter b) σ).
  Qed.
End Code.
