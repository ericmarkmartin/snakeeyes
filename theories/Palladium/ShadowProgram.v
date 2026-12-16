From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Attributes ExceptionStack
  ContextManager Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionCalls ExpressionMachine FrameSteps
  StackProgram ManagerStack GetterHeap ManagerHeap ManagerMethod StatementSlots Statements
  StatementCheck StatementRuns StatementGraph.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The two scopes use the same manager. The first entry rewrites its
   class's exit and returns the receiver. A second read either returns
   a different object or raises before the local is rebound. *)
Definition shadow_reply (fails : bool) w : api_result nat nat :=
  match w with
  | Installed _ => entry_reply w
  | Replaced => if fails then Raised 13 else Returned 6
  end.
Definition shadow_attrs fails := manager_attrs_with (shadow_reply fails).
Definition shadow_api fails :=
  ExpressionRuntime (λ _, impossible_effect) (generic_get (shadow_attrs fails))
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition shadow_config fails :=
  ManagerServices (shadow_attrs fails) (λ _ _ _, 11) 12 (λ _ _,18) (λ _ _,Some 19)
    (λ _ obj w reply after, reply = exit_test ExitSuppresses obj ∧ after = w).
Definition shadow_dispatch := manager_dispatch ExitSuppresses.
Definition shadow_stack fails t :=
  stack_program shadow_dispatch (shadow_api fails) manager_bodies (scoped_error t).
Definition shadow_calls fails t := stack_semantics (shadow_stack fails t).
Definition shadow_effective fails t :=
  replace_calls (shadow_api fails) (call (shadow_calls fails t)).
Definition shadow_models fails t := stack_context (shadow_stack fails) t (shadow_config fails).
Definition shadow_model fails := shadow_models fails outer_scope.

(* def nested(manager, x, echo):
       with manager as x:
           with manager as x:
               return echo(x)
           return x
       return echo(x)
*)
Definition shadow_names := ["manager";"x";"echo"].
Definition shadow_table : pools nat := Pools [] [].
Definition shadow_args := [2;12;8].
Definition shadow_echo := Stmt.End (return_call "echo" "x").
Definition shadow_inner :=
  Stmt.With (Expr.Local "manager") "x" shadow_echo (Stmt.End (Expr.Return (Expr.Local "x"))).
Definition shadow_source := Stmt.With (Expr.Local "manager") "x" shadow_inner shadow_echo.
Definition shadow_code :=
  Stmt.Manage [ReadLocal 0] (Some 1)
    (Stmt.Manage [ReadLocal 1] (Some 0)
       (Stmt.Finish [ReadLocal 4;ReadLocal 0;InvokeObject 1])
       (Stmt.Finish [ReadLocal 0]))
    (Stmt.Finish [ReadLocal 3;ReadLocal 0;InvokeObject 1]).
Definition shadow_action fails :=
  evaluate_statement (shadow_effective fails) (shadow_models fails)
    shadow_table outer_scope shadow_names shadow_source shadow_args.
Definition shadow_job fails :=
  statement_stack (shadow_stack fails) outer_scope (shadow_config fails) id
    shadow_table shadow_code shadow_args.

Lemma checked_shadow :
  check_parameters shadow_table shadow_names 3 shadow_source = Some shadow_code.
Proof. done. Qed.
Lemma shadow_sites : statement_sites shadow_code = [].
Proof. done. Qed.

(* A target introduced only by an inner block may be unbound if
   entry never succeeded. The enclosing continuation cannot use it
   without some earlier slot for that name. *)
Example unbound_target :
  let get := Stmt.End (Expr.Return (Expr.Local "y")) in
  let inner := Stmt.With (Expr.Local "manager") "y" get get in
  check_parameters shadow_table shadow_names 3
    (Stmt.With (Expr.Local "manager") "x" inner get) = None.
Proof. done. Qed.

Definition retained_value (fails : bool) := if fails then 2 else 6.
Definition shadow_answer fails :=
  ([2;retained_value fails;8], @Returned nat nat (retained_value fails)).
