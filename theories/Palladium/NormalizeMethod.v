From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack CallExecution
  NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame OperandSort SortCheck SortExamples
  StackProgram StackRuns BoundProgram BoundResults Block BlockCheck BlockProgram
  Normalize NormalizeRuns.

Local Open Scope string_scope.

Definition method_blocks key := normalize_body (method_bodies key).
Definition method_normalized := block_program method_dispatch method_api method_blocks 7.
Definition method_normalized_calls := stack_semantics method_normalized.

(* The target descriptor runs before the argument call. Both the old
   wrapper and the caller's second reference to x stay in scope. *)
Example method_order :
  initializers (method_blocks MethodOuter) =
    [(inr 0, Expr.Local (inl "x"));
     (inr 1, Expr.NameLiteral 0);
     (inr 2, Expr.GetAttr (read_slot 0) (read_slot 1));
     (inr 3, Expr.Local (inl "switch"));
     (inr 4, Expr.Local (inl "x"));
     (inr 5, Expr.Call (read_slot 3) [read_slot 4]);
     (inr 6, Expr.Call (read_slot 2) [read_slot 5])] ∧
  body_statement (returning (method_blocks MethodOuter)) =
    Expr.Return (read_slot 6).
Proof. by split. Qed.

Lemma method_checked f xs w key :
  method_dispatch f xs w = PythonFrame key ->
  is_Some (analyze_frame (method_bodies key) (length xs)).
Proof.
  intros H. apply method_python in H.
  destruct key; destruct H as [H1 H2]; try rewrite H2; try rewrite H1;
    by eexists; reflexivity.
Qed.

Theorem generated_method_agrees f xs w r t :
  call method_normalized_calls f xs w r t <-> call method_calls f xs w r t.
Proof.
  apply (normalized_calls method_api method_bodies method_dispatch
    (callbacks (reject_call 7)) method_checked).
Qed.

Theorem generated_method_terminates phase history :
  stack_terminates method_normalized (Dispatching 10 method_args []) ((phase,history),None)
    (method_answer phase) (method_after (phase,history)).
Proof. rewrite call_termination. apply generated_method_agrees. by apply bound_outer_at. Qed.

(* Internal results may be scalars. Python callers and arguments
   require objects even in a normalized block. *)
Example normalized_scalars :
  let raw := normalize_body (use_body (Expr.Return raw_operand)) in
  fst <$> analyze_block raw 2 = Some ScalarSort ∧
  object_block raw 2 = None ∧
  analyze_block (normalize_body (use_body use_raw)) 2 = None ∧
  is_Some (object_block (normalize_body (use_body use_boxed)) 2).
Proof. repeat split. by eexists; reflexivity. Qed.
