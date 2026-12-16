From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Interop
  NativeExamples CallStack Participants CallExecution NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEval
  ExpressionEffects ExpressionFrame FrameControl FrameSteps FrameStackRuns StackProgram
  RecursiveModel.

Local Open Scope string_scope.

(* def forward(x):
       return x.next(x)

   The descriptor runs before the argument is read. The body is
   shared between all calls, for every countdown and for Endless. *)
Definition forward_next :=
  Expr.Return (Expr.Call (Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0))
    [Expr.Local "x"]).
Definition next_pool := Pools [] next_names.
Definition next_bodies (_ : unit) := Body 5 ["x"] next_pool forward_next.
Definition next_instructions :=
  [ReadLocal 0; LoadNameLiteral 0; LookupAttribute; ReadLocal 0; InvokeObject 1].
Lemma lower_next : lower_frame (next_bodies tt) [2] = Some next_instructions.
Proof. reflexivity. Qed.

(* The call operation in the isolated API is deliberately unavailable.
   The stack will take a Request and enter the selected participant. *)
Definition next_api :=
  ExpressionRuntime (λ _, impossible_effect) (generic_get next_attributes)
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition next_program := stack_program next_dispatch next_api next_bodies 7.
Definition next_calls := stack_semantics next_program.
Definition next_effective := replace_calls next_api (call next_calls).

Lemma next_read calls w :
  effect_at (instruction_effect (replace_calls next_api calls) next_pool [ObjectValue 2]
    LookupAttribute [ObjectValue 6;ObjectValue 2]) w
    (Returned (ObjectValue (next_callable w))) (after_getter w).
Proof. exact (lift_value_at ObjectValue _ _ _ _ (next_get w)). Qed.

Lemma evaluate_next calls mode w post :
  evaluate_return (replace_calls next_api calls) next_pool
      (body_locals (next_bodies tt) [2]) mode forward_next w post <->
  observe_effect mode (calls (next_callable w) [2]) (after_getter w)
    (λ x, post (Returned (ObjectValue x))) (λ e, post (Raised e)).
Proof.
  cbn [forward_next evaluate_return evaluate evaluate_all followed].
  rewrite /= !observe_success.
  rewrite (observe_at mode _ w _ _ _ _ (next_read calls w)) /= observe_success.
  exact (observe_lift ObjectValue (calls (next_callable w) [2]) mode (after_getter w)
    (λ v, post (Returned v)) (λ e, post (Raised e))).
Qed.

Lemma next_execution calls w out after :
  frame_execution (next_bodies tt) (replace_calls next_api calls) [2] w out after <->
  calls (next_callable w) [2] (after_getter w) out after.
Proof.
  rewrite (frame_execution_source _ _ _ _ _ _ _ lower_next) (evaluate_next calls).
  split.
  - intros ([v|e] & next & Hrun & Hpost); destruct out; simpl in Hpost;
      destruct Hpost as [Heq Hstate]; simplify_eq; done.
  - intros Hrun. exists out, after. split; first done. by destruct out.
Qed.

(* This equation alone would admit spurious solutions for Endless.
   Its left hand side is the least relation induced by actual control
   flow. We will separately count all terminating traces. *)
Theorem next_enter w out after :
  enter next_calls (PythonFrame tt) 3 [2] w out after <->
  call next_calls (next_callable w) [2] (after_getter w) out after.
Proof.
  rewrite /next_calls /next_program /stack_program executed_python.
  by apply next_execution.
Qed.
