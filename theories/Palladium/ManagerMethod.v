From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes ContextManager
  ExceptionStack Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameSteps FrameChecked
  StackProgram ManagerStack ManagerHeap GetterHeap.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Inductive manager_case :=
  | BodyReturns | ExitRejects | ExitSuppresses | ExitPropagates | ExitReplaces | TruthRejects.
Definition body_ok c := match c with BodyReturns | ExitRejects => true | _ => false end.
Definition exit_ok c := match c with ExitRejects | ExitReplaces => false | _ => true end.

(* These are different __bool__ behaviors of a returned exception
   object. None needs no test on the normal return path. Its ordinary
   false verdict is included for completeness. *)
Definition exit_test c (x : nat) : api_result bool nat :=
  if Nat.eqb x 12 then Returned false else
  if Nat.eqb x 13 then match c with
    | ExitSuppresses => Returned true
    | ExitPropagates => Returned false
    | _ => Raised 16
    end
  else Raised 16.
Definition manager_config c :=
  ManagerServices manager_attrs (λ _ _ _, 11) 12 (λ _ _,18) (λ _ _,Some 19)
    (λ _ obj w reply after, reply = exit_test c obj ∧ after = w).

(* Two already bound Python callables. The first supplies its
   receiver from the pool. The second uses an ordinary object call
   and returns the result of the native Echo on the middle argument. *)
Inductive manager_frame := GetValue | UseException.
Definition manager_bodies key : expression_body string nat :=
  match key with
  | GetValue => Body 4 [] (Pools [2] read_names)
      (Expr.Return (Expr.GetAttr (Expr.Constant 0) (Expr.NameLiteral 0)))
  | UseException => Body 15 ["cls";"value";"trace"] (Pools [8] [])
      (Expr.Return (Expr.Call (Expr.Constant 0) [Expr.Local "value"]))
  end.

Definition manager_api :=
  ExpressionRuntime (λ _, impossible_effect) (generic_get manager_attrs)
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition outer_scope := Handlers (Some 17) [None; Some 13].
Definition body_scope := push_frame (Some 13) outer_scope.
Definition scoped_error (t : handler_stack nat) :=
  if bool_decide (visible_handler t = Some 13) then 17 else 13.
Definition manager_dispatch c (f : nat) (xs : list nat) (_ : access_state)
    : destination manager_frame callback :=
  if bool_decide (f = 3 ∧ xs = []) then PythonFrame GetValue else
  if bool_decide (f = 5 ∧ length xs = 3) then PythonFrame UseException else
  if bool_decide (((f = 7 ∧ body_ok c = true) ∨ (f = 8 ∧ exit_ok c = true)) ∧
       length xs = 1) then NativeEntry Echo else OtherEntry.
Definition manager_program_at c t := stack_program (manager_dispatch c) manager_api manager_bodies
  (scoped_error t).
Definition manager_calls_at c t := stack_semantics (manager_program_at c t).
Definition managed_api c t := replace_calls manager_api (call (manager_calls_at c t)).

Lemma manager_python c f xs w key :
  manager_dispatch c f xs w = PythonFrame key ->
    match key with
    | GetValue => f = 3 ∧ xs = []
    | UseException => f = 5 ∧ length xs = 3
    end.
Proof.
  rewrite /manager_dispatch. repeat case_bool_decide; try discriminate; by intros [= <-].
Qed.
Lemma manager_native c f xs w key :
  manager_dispatch c f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  rewrite /manager_dispatch. repeat case_bool_decide; try discriminate.
  intros _. destruct xs as [|x [|y xs]]; simpl in *; eauto; naive_solver.
Qed.
Example saved_exit_checked : check_frame (manager_bodies UseException) 3 = true.
Proof. reflexivity. Qed.
