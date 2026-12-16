From Stdlib Require Import String.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionRuns ExpressionFrame OperandSort ExpressionSort SortCheck SortServices.

Local Open Scope string_scope.

Definition use_table : pools nat := Pools [] [].
Definition use_locals (f x : nat) := [("f",ObjectValue f);("x",ObjectValue x)].
Definition raw_operand := Expr.RawLength (Expr.Local "x").
Definition use_raw := Expr.Return (Expr.Call (Expr.Local "f") [raw_operand]).
Definition use_boxed := Expr.Return
  (Expr.Call (Expr.Local "f") [Expr.BoxInteger raw_operand]).
Definition use_body statement := Body 9 ["f";"x"] use_table statement.
Definition use_code := [ReadLocal 0;ReadLocal 1;MeasureLength;MakeInteger;InvokeObject 1].

(* These checks are independent of identity equality, of the selected
   callable implementation and of the effects of integer construction. *)
Example standalone_scalar f x :
  analyze_return use_table (use_locals f x) (Expr.Return raw_operand) =
    Some (ScalarSort,[ReadLocal 1;MeasureLength]).
Proof. reflexivity. Qed.

Example raw_cannot_leave_frame :
  analyze_frame (use_body (Expr.Return raw_operand)) 2 = None.
Proof. reflexivity. Qed.

Example raw_argument_rejected f x :
  analyze_return use_table (use_locals f x) use_raw = None ∧
  analyze_frame (use_body use_raw) 2 = None.
Proof. by split. Qed.

Example boxed_argument_accepted f x :
  analyze_return use_table (use_locals f x) use_boxed = Some (RefSort,use_code) ∧
  analyze_frame (use_body use_boxed) 2 = Some use_code ∧
  service_sites SharedCalls use_code = [MeasureLength;MakeInteger] ∧
  service_sites AtomicCalls use_code = [MeasureLength;MakeInteger;InvokeObject 1].
Proof. repeat split. Qed.

Example malformed_arguments :
  analyze_frame (use_body use_boxed) 1 = None ∧
  analyze_frame (use_body (Expr.Return (Expr.Constant 0))) 2 = None ∧
  analyze_frame (use_body (Expr.Return (Expr.Global 0))) 2 = None ∧
  analyze_frame (use_body (Expr.Return (Expr.Local "missing"))) 2 = None ∧
  analyze_frame (use_body (Expr.Return (Expr.GetAttr (Expr.Local "x") raw_operand))) 2 = None ∧
  analyze_frame (use_body (Expr.Return (Expr.BoxInteger (Expr.Local "x")))) 2 = None.
Proof. repeat split. Qed.

(* A checked program can still block at an unimplemented service.
   This tests the boundary between operand checks and Iris safety. *)
Local Definition blocked : expression_runtime unit nat :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Local Definition pool := Pools [] [(6,[])].
Local Definition blocked_read := Expr.Return (Name:=string) (Expr.Global 0).
Local Definition blocked_code := [LoadNameLiteral 0;ResolveGlobal].

Example checked_but_blocked :
  analyze_return pool [] blocked_read = Some (RefSort,blocked_code) ∧
  service_sites SharedCalls blocked_code = [ResolveGlobal] ∧
  ¬ adequate (Λ:=expression_machine blocked pool []) NotStuck
    (Evaluating [] blocked_code) (tt,None) (λ _ _, True).
Proof.
  split; first done. split; first done.
  rewrite -(lower_return_safe blocked pool [] blocked_read blocked_code eq_refl).
  cbn [blocked_read evaluate_return evaluate followed].
  intros [_ H]. specialize (H (Returned (ObjectValue 6)) tt (conj eq_refl eq_refl)).
  by destruct H as [(r & u & out & after & Hblocked & _) _].
Qed.
