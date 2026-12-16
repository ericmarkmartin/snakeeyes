From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Effects Attributes Boxing Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionLength FrameSteps
  FrameBuiltin LengthSpecialize Block BlockCheck BlockProgram CloseArguments
  SavedGlobalModel SavedGlobalProgram BoxedModel BoxedProgram BlockScalar BlockLengthSlot.

Local Open Scope string_scope.

(* Three implementations of the same public caller.
     def read(x): return target(x)
   Expanded runs a Python implementation of callable 5 with captured
   argument switch. Compressed runs the corresponding size service
   and integer constructor. Inlined can also omit the global read
   and call when evidence at entry identifies the same callable. *)
Inductive measurement_profile := Expanded | Compressed | Inlined.
Inductive measurement_frame :=
  | MeasureCaller (observed : binding_state)
  | MeasureBuiltin
  | MeasureSwitch.

Definition nested_query := global_unary 0 (Expr.Local "x").
Definition nested_statement profile observed :=
  match profile with
  | Inlined => specialize_length target_table
      (target_snapshot (Some (selected_target observed))) nested_query
  | _ => nested_query
  end.
Definition nested_pool := Pools [3] [].
Definition open_measure :=
  Block (initializers (length_block BoxSaved))
    (Body 6 ["switch";"x"] nested_pool (Expr.Return (final_expression BoxSaved))).
Definition closed_measure :=
  Block (("switch",Expr.Constant 0) :: initializers open_measure)
    (Body 6 ["x"] nested_pool (Expr.Return (final_expression BoxSaved))).

Example closed_measure_ok : close_arguments open_measure [0] = Some ([3],closed_measure).
Proof. done. Qed.

Lemma open_measure_ok : object_block open_measure 2 = Some (length_segments BoxSaved).
Proof. done. Qed.

Definition nested_bodies profile key :=
  match key with
  | MeasureCaller w => Block [] (Body 9 ["x"] target_table (nested_statement profile w))
  | MeasureBuiltin =>
      match profile with
      | Expanded => closed_measure
      | _ => Block [] (boxed_length_body 6)
      end
  | MeasureSwitch => Block [] (global_bodies Switch)
  end.

Definition measured_api mode :=
  ExpressionRuntime read_target (generic_get switch_attributes)
    (λ _ _, impossible_effect) 1000 (measure_action mode) (box_integer cached_ints).
Definition nested_runtime profile mode :=
  match profile with Expanded => boxed_api mode | _ => measured_api mode end.

Definition nested_select (f : nat) (xs : list nat) (w : binding_state)
    : destination measurement_frame callback :=
  if bool_decide (f = 10 ∧ xs = [2]) then PythonFrame (MeasureCaller w) else
  if bool_decide (f = 5 ∧ length xs = 1) then PythonFrame MeasureBuiltin else
  if bool_decide (f = 3 ∧ xs = [2]) then PythonFrame MeasureSwitch else
  if bool_decide (f = 8 ∧ length xs = 1) then NativeEntry Echo else OtherEntry.

Definition nested_program profile mode :=
  block_program nested_select (nested_runtime profile mode) (nested_bodies profile) 7.
Definition nested_calls profile mode := stack_semantics (nested_program profile mode).
Definition nested_api profile mode :=
  replace_calls (nested_runtime profile mode) (call (nested_calls profile mode)).

Lemma nested_entry f xs w key :
  nested_select f xs w = PythonFrame key ->
  match key with
  | MeasureCaller observed => f = 10 ∧ xs = [2] ∧ observed = w
  | MeasureBuiltin => f = 5 ∧ length xs = 1
  | MeasureSwitch => f = 3 ∧ xs = [2]
  end.
Proof. unfold nested_select. repeat case_bool_decide; try done. all: intros [= <-]; naive_solver. Qed.

Lemma nested_native f xs w key :
  nested_select f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  unfold nested_select. repeat case_bool_decide; try discriminate.
  intros _. destruct xs as [|x [|y xs]]; simpl in *; eauto; naive_solver.
Qed.

Example inline_hit : nested_statement Inlined PickInstalled = explicit_length (Expr.Local "x").
Proof. done. Qed.

Example inline_miss : nested_statement Inlined EchoInstalled = nested_query.
Proof. done. Qed.
