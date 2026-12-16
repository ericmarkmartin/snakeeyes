From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop Participants CallExecution Evaluation.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameStackRuns ParameterCall.

(* A runtime activation can carry additional fields. Only these
   projections are needed to reenter a selected Python body. *)
Record activation_path (Frame Id : Type) := ActivationPath {
  path_code : Frame;
  path_function : Id;
  path_values : list Id
}.
Arguments ActivationPath {Frame Id} _ _ _.
Arguments path_code {Frame Id} _.
Arguments path_function {Frame Id} _.
Arguments path_values {Frame Id} _.

Section Dispatch.
  Context {W A Id Frame Native : Type}.
  Variable engine : evaluator W A Id Id.
  Variable path : A -> activation_path Frame Id.
  Variable m : call_semantics W Id Id Frame Native.
  Local Notation f a := (path_function (path a)).
  Local Notation xs a := (path_values (path a)).
  Local Notation key a := (path_code (path a)).

  Definition activation_selected a w :=
    Interop.resolve m (f a) (xs a) w = PythonFrame (key a).

  (* The activation has already been prepared. No new global lookup
     or argument evaluation is permitted at this boundary. *)
  Definition activation_routes :=
    ∀ a w, activation_selected a w ->
      ∀ out u, call m (f a) (xs a) w out u <-> eval_frame engine a w out u.

  Lemma packet_enters report q a w spare :
    activation_routes ->
    packet_plan q = Some (xs a,spare) -> packet_function q = f a ->
    activation_selected a w ->
    ∀ out u, parameter_call report m q w out u <-> eval_frame engine a w out u.
  Proof.
    intros Hroute Hplan Hfn Hselected out u.
    by rewrite (parameter_accepted report m q _ _ Hplan) Hfn (Hroute a w Hselected).
  Qed.
End Dispatch.

Section Python.
  Context `{EqDecision Name} {W A Id Frame Native C K : Type}.
  Variable engine : evaluator W A Id Id.
  Variable path : A -> activation_path Frame Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  Definition run_activation a := frame_execution (bodies (path_code (path a)))
    actual (path_values (path a)).

  (* The evaluator's ordinary dispatch can be the operational
     expression machine. Its calls use the very same mixed stack. *)
  Theorem python_activation_routes :
    (∀ a w out u, eval_frame engine a w out u <-> run_activation a w out u) ->
    activation_routes engine path m.
  Proof.
    intros Hrun a w Hselect r u.
    rewrite (call_selected m _ _ w _ Hselect) Hrun. apply executed_python.
  Qed.
End Python.
