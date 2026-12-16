From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Interop NativeExamples
  NativeStack NativeStackRuns CallStack CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionExact FrameSteps FrameExact FrameProjection StackRuns StackProgram
  SavedGlobalModel BoxedModel SortExamples SortProgram SortOutcomes CacheMachine.

Section Runs.
  Variable misses : miss_policy.
  Variable mode : length_mode.
  Local Notation api := (cache_api misses mode).
  Local Notation m := (cache_calls misses mode).
  Local Notation high := (use_calls mode).
  Hypothesis Hmode : cache_profile misses mode.

  Theorem cache_at f x v :
    effect_at (call m 10 [f;x]) v (use_reply mode f x EchoInstalled) (cache_after mode x v).
  Proof.
    apply (exact_python cache_select (cache_base misses mode) use_bodies (callbacks (reject_call 7)) tt);
      [done|by eexists; reflexivity|].
    have Hmeasure : expression_at api use_table (use_locals f x) raw_operand v
      (tagged_exit (λ n, ScalarValue (length_Z n)) (measure_result mode x EchoInstalled)) v.
    { eapply exact_measure with (x := x); [apply exact_local; done|by intros]. }
    unfold use_reply, boxed_operand, cache_after.
    destruct (measure_result mode x EchoInstalled) as [n|e] eqn:Hsize.
    - have Hsupported := cache_supported_measure misses mode x n Hmode Hsize.
      have Harg : expression_at api use_table (use_locals f x) (Expr.BoxInteger raw_operand)
        v (tagged_exit ObjectValue (constructed n)) (cache_advance n v).
      { eapply exact_box; [exact Hmeasure|exact (cache_read_at misses n v Hsupported)]. }
      destruct (constructed n) as [y|e].
      + eapply exact_call with (f := f) (xs := [y]) (ready := cache_advance n v).
        * apply exact_local. done.
        * eapply exact_cons; [exact Harg|apply exact_no_args].
        * apply cache_call_at.
      + eapply argument_error with (f := f); [apply exact_local; done|].
        by apply first_error.
    - eapply argument_error with (f := f); [apply exact_local; done|].
      apply first_error. by apply operand_error.
  Qed.

  Theorem cache_terminates f x v :
    stack_terminates (cache_program misses mode) (Dispatching 10 [f;x] []) (v,None)
      (use_reply mode f x EchoInstalled) (cache_after mode x v).
  Proof. rewrite call_termination. by apply cache_at. Qed.

  (* Observation at the one public graph. The full abstract stack
     still determines the result on every entry and exit, including
     fallback calls and misapplied callables. *)
  Definition fixed_calls : call_semantics unit nat nat unit callback :=
    CallSemantics (λ f xs _, resolve high f xs EchoInstalled)
      (λ key f xs _ out _, enter high key f xs EchoInstalled out EchoInstalled).

  Lemma cache_call_projection : projects_calls fst (λ _, True) (call fixed_calls) (call m).
  Proof.
    intros f xs v r t Hrun _. split; last done.
    change (call high f xs EchoInstalled r EchoInstalled).
    destruct (use_select f xs EchoInstalled) as [[]|key|] eqn:Hsel.
    - unfold use_select in Hsel. case_bool_decide as H; last by case_bool_decide.
      destruct H as [-> Hlen]. destruct xs as [|g [|x [|y ys]]]; try discriminate.
      apply cache_at in Hrun as [-> _]. by apply use_at.
    - destruct (use_unary _ _ _ _ Hsel) as [y ->].
      apply cache_call_at in Hrun as [-> _]. by apply use_callee_at.
    - rewrite (call_selected m f xs v OtherEntry Hsel) native_external_run in Hrun.
      rewrite (call_selected high f xs EchoInstalled OtherEntry Hsel) native_external_run.
      by destruct Hrun.
  Qed.
End Runs.
