From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionFrame
  ExpressionBoundary StackProgram Block BlockCheck BlockTyping BlockBody BlockProgram
  CloseServices SavedGlobalModel SavedGlobalProgram BoxedModel BoxedHeap BoxedSupport
  BlockScalar NestedMeasure NestedServices.

Definition query_ops profile w :=
  match profile, w with
  | Inlined, PickInstalled | Inlined, PickAndRaise => measured_ops
  | _, _ => dynamic_ops
  end.

Section Entry.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable mode : length_mode.
  Local Notation extra := (integer_extra γ).
  Local Notation native := (callbacks (reject_call 7)).
  Local Notation ready profile :=
    (block_ready (nested_api profile mode) (nested_bodies profile)
      (nested_calls profile mode) γ integer_heap extra).
  Local Notation checked profile :=
    (block_on_stack nested_select (nested_runtime profile mode) (nested_bodies profile)
      native γ integer_heap extra).

  Lemma query_ready profile w :
    ready profile (MeasureCaller w) 10 [2] w.
  Proof.
    apply (checked profile (MeasureCaller w) 10 [2] w (ReturnCode (query_ops profile w))).
    - by destruct profile,w.
    - constructor; first by exists (global_plain [16]).
      constructor; [by exists (global_plain [])|done].
    - have Hchoice : query_ops profile w = dynamic_ops ∨ query_ops profile w = measured_ops.
      { destruct profile,w; first [by left|by right]. }
      destruct Hchoice as [-> | ->]; [apply dynamic_services|apply measured_services].
  Qed.

  Lemma expanded_ready x w :
    ready Expanded MeasureBuiltin 5 [x] w.
  Proof.
    apply (closed_on_stack nested_select (boxed_api mode) (nested_bodies Expanded)
      native γ integer_heap extra MeasureBuiltin 5 [x] w open_measure [0] [3]
      (length_segments BoxSaved)).
    - apply closed_measure_ok.
    - apply open_measure_ok.
    - constructor; first by exists (global_plain []).
      constructor; [by exists (global_plain [4;11])|done].
    - apply expanded_services.
  Qed.

  Lemma compact_ready profile x w :
    profile ≠ Expanded ->
    ready profile MeasureBuiltin 5 [x] w.
  Proof.
    intros Hprofile. apply (checked profile MeasureBuiltin 5 [x] w (ReturnCode measured_ops)).
    - by destruct profile.
    - destruct profile; first done.
      all: constructor; [by exists (global_plain [])|done].
    - destruct profile; first done. all: apply measured_services.
  Qed.

  Theorem nested_ready profile key f xs w :
    nested_select f xs w = PythonFrame key -> ready profile key f xs w.
  Proof.
    intros H. apply nested_entry in H. destruct key.
    - destruct H as [-> [-> ->]]. apply query_ready.
    - destruct H as [-> Hlength].
      destruct xs as [|x [|y xs]]; try discriminate.
      destruct profile; first apply expanded_ready. all: by apply compact_ready.
    - destruct H as [-> ->]. apply (checked profile MeasureSwitch 3 [2] w
        (ReturnCode [ReadLocal 0;LoadNameLiteral 0;LookupAttribute])).
      + done.
      + constructor; first by exists (global_plain [15]).
        constructor; [by exists (global_plain [])|done].
      + apply trigger_services.
  Qed.
End Entry.
