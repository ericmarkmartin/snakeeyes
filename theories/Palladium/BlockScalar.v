From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  FrameSteps OperandSort SortExamples Block BlockControl BlockCheck BlockProgram
  SavedGlobalModel SavedGlobalProgram BoxedModel BoxedProgram BlockCapture.

Local Open Scope string_scope.

(* Save a bounded scalar. A callback changes how a fresh length is
   computed, and integer construction itself can fail. The three
   object programs vary only where they observe those effects. *)
Inductive length_strategy := BoxSaved | BoxFresh | BoxFirst.
Definition first_expression strategy :=
  match strategy with
  | BoxFirst => Expr.BoxInteger raw_operand
  | _ => raw_operand
  end.
Definition final_expression strategy : Expr.expression string :=
  match strategy with
  | BoxSaved => Expr.BoxInteger (Expr.Local "saved")
  | BoxFresh => Expr.BoxInteger raw_operand
  | BoxFirst => Expr.Local "saved"
  end.

Definition across_switch initial final :=
  Block [("saved",initial); ("item",switch_call)]
    (Body 9 ["switch";"x"] target_table (Expr.Return final)).
Definition length_block strategy :=
  across_switch (first_expression strategy) (final_expression strategy).
Definition raw_block := across_switch raw_operand (Expr.Local "saved").

Definition save_measure strategy :=
  match strategy with
  | BoxFirst => [ReadLocal 1;MeasureLength;MakeInteger]
  | _ => [ReadLocal 1;MeasureLength]
  end.
Definition return_measure strategy :=
  match strategy with
  | BoxSaved => [ReadLocal 1;MakeInteger]
  | BoxFresh => [ReadLocal 3;MeasureLength;MakeInteger]
  | BoxFirst => [ReadLocal 1]
  end.
Definition length_segments strategy :=
  SaveCode (save_measure strategy) (SaveCode bind_switch (ReturnCode (return_measure strategy))).
Definition raw_segments :=
  SaveCode (save_measure BoxSaved) (SaveCode bind_switch (ReturnCode [ReadLocal 1])).

Lemma checked_length_block strategy :
  object_block (length_block strategy) 2 = Some (length_segments strategy).
Proof. by destruct strategy. Qed.

Example checked_raw_block :
  analyze_block raw_block 2 = Some (ScalarSort,raw_segments) ∧
  object_block raw_block 2 = None.
Proof. done. Qed.

Inductive snapshot_label := Snapshot | SwitchLength.
Definition length_select (f : nat) (xs : list nat) (_ : binding_state)
    : destination snapshot_label callback :=
  if bool_decide (f = 10 ∧ xs = length_args) then PythonFrame Snapshot else
  if bool_decide (f = 3 ∧ xs = [2]) then PythonFrame SwitchLength else OtherEntry.
Definition length_blocks strategy key :=
  match key with
  | Snapshot => length_block strategy
  | SwitchLength => Block [] (global_bodies Switch)
  end.

Definition length_program strategy mode :=
  block_program length_select (boxed_api mode) (length_blocks strategy) 7.
Definition length_semantics strategy mode := stack_semantics (length_program strategy mode).
Definition length_interface strategy mode :=
  replace_calls (boxed_api mode) (call (length_semantics strategy mode)).

Lemma length_python f xs w key :
  length_select f xs w = PythonFrame key ->
    match key with Snapshot => f = 10 ∧ xs = length_args | SwitchLength => f = 3 ∧ xs = [2] end.
Proof.
  rewrite /length_select. repeat case_bool_decide; try discriminate; by intros [= <-].
Qed.
