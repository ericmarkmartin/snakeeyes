From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Attributes Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameSteps StackProgram
  FrameChecked SavedGlobalModel.

Local Open Scope string_scope.

(* def outer(switch, x, y):
       return target(x, switch(x), target(y), x)
   def switch(x): return x.trigger
   def pick(a, b, c, d): return c *)
Inductive global_frame := Outer | Switch | Pick.
Definition target_table := Pools [] target_names.
Definition trigger_table := Pools [] trigger_names.
Definition switch_call := Expr.Call (Expr.Local "switch") [Expr.Local "x"].
Definition target_call := Expr.Call (Expr.Global 0) [Expr.Local "y"].
Definition outer_result := Expr.Call (Expr.Global 0)
  [Expr.Local "x"; switch_call; target_call; Expr.Local "x"].
Definition global_bodies label :=
  match label with
  | Outer => Body 9 ["switch";"x";"y"] target_table (Expr.Return outer_result)
  | Switch => Body 4 ["x"] trigger_table
      (Expr.Return (Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0)))
  | Pick => Body 6 ["a";"b";"c";"d"] (Pools [] []) (Expr.Return (Expr.Local "c"))
  end.
Definition binding_api :=
  ExpressionRuntime read_target (generic_get switch_attributes)
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).

(* A fixed entry profile. The arguments of the picker may alias in
   any combination. The receiver and the module's name identity are
   fixed for this sample. Unsupported calls raise exception 7. *)
Definition outer_args := [3;2;12].
Definition global_dispatch (f : nat) (xs : list nat) (_ : binding_state)
    : destination global_frame callback :=
  if bool_decide (f = 10 ∧ xs = outer_args) then PythonFrame Outer else
  if bool_decide (f = 3 ∧ xs = [2]) then PythonFrame Switch else
  if bool_decide (f = 5 ∧ length xs = 4) then PythonFrame Pick else
  if bool_decide (f = 8 ∧ length xs = 1) then NativeEntry Echo else OtherEntry.
Definition binding_program := stack_program global_dispatch binding_api global_bodies 7.
Definition binding_calls := stack_semantics binding_program.
Definition effective_binding := replace_calls binding_api (call binding_calls).

Lemma global_python f xs w key :
  global_dispatch f xs w = PythonFrame key ->
    match key with
    | Outer => f = 10 ∧ xs = outer_args
    | Switch => f = 3 ∧ xs = [2]
    | Pick => f = 5 ∧ length xs = 4
    end.
Proof.
  rewrite /global_dispatch. repeat case_bool_decide; try discriminate; by intros [= <-].
Qed.

Lemma global_native f xs w key :
  global_dispatch f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  rewrite /global_dispatch. repeat case_bool_decide; try discriminate.
  intros _. destruct xs as [|x [|y xs]]; simpl in *; eauto; naive_solver.
Qed.

Example pick_checked : check_frame (global_bodies Pick) 4 = true.
Proof. reflexivity. Qed.

(* The sufficient call-only checker needs semantic rules for these
   two frames, whose dynamic actions are supplied by this runtime. *)
Example needs_resolution : check_frame (global_bodies Outer) 3 = false.
Proof. reflexivity. Qed.
Example needs_descriptor : check_frame (global_bodies Switch) 1 = false.
Proof. reflexivity. Qed.
