From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  OperandSort Block BlockCheck CloseArgument CloseArguments CloseCheck.

Local Open Scope string_scope.

(* Closing f, x, and y leaves one positional parameter z. The
   two hidden arguments can share the very same pool slot. *)
Definition partial_pool := Pools [5;2] [].
Definition partial_return := Expr.Return (Expr.Call (Expr.Local "f")
  [Expr.Local "x";Expr.Local "y";Expr.Local "z"]).
Definition fully_applied_call := Block [] (Body 6 ["f";"x";"y";"z"] partial_pool partial_return).
Definition partial_call := Block
  [("y",Expr.Constant 1);("x",Expr.Constant 1);("f",Expr.Constant 0)]
  (Body 6 ["z"] partial_pool partial_return).
Definition apply_three :=
  ReturnCode [ReadLocal 0;ReadLocal 1;ReadLocal 2;ReadLocal 3;InvokeObject 3].

Example close_aliases : close_arguments fully_applied_call [0;1;1] = Some ([5;2;2],partial_call).
Proof. done. Qed.

Example partial_checked :
  object_block partial_call 1 = Some
    (SaveCode [LoadConstant 1] (SaveCode [LoadConstant 1] (SaveCode [LoadConstant 0] apply_three))).
Proof. by rewrite (closed_object _ _ _ _ _ close_aliases). Qed.

Example invalid_capture_count :
  close_arguments fully_applied_call [0;1;1;1;1] = None ∧
  object_block partial_call 2 = None ∧ object_block partial_call 0 = None.
Proof. done. Qed.

Example missing_capture : close_arguments fully_applied_call [0;2] = None.
Proof. done. Qed.

Example reject_duplicate :
  close_arguments (Block [] (Body 6 ["x";"x"] partial_pool (Expr.Return (Expr.Local "x"))))
    [1] = None.
Proof. done. Qed.

(* Supplying an object where a scalar is required still fails. *)
Example reject_captured_object :
  let b := Block [] (Body 6 ["x"] partial_pool
    (Expr.Return (Expr.BoxInteger (Expr.Local "x")))) in
  ∃ closed, close_arguments b [1] = Some ([2],closed) ∧ analyze_block closed 0 = None.
Proof. eexists. split; reflexivity. Qed.
