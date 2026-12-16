From iris.base_logic.lib Require Import ghost_var mono_nat.
From iris.program_logic Require Import adequacy weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples NativeStack
  CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  ExpressionTransition FrameSteps FrameBody StackWP StackGraph StackProgram PrivateSafety
  PrivateCounter SavedGlobalModel BoxedModel BoxedHeap BoxedSupport SortExamples SortProgram
  SortOutcomes SortLift CacheMachine CacheSites CacheRuns.

Section Reuse.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat), !mono_natG Σ}.
  Variable γ : object_names.
  Variable ξ : gname.
  Variable misses : miss_policy.
  Variable mode : length_mode.
  Hypothesis Hmode : cache_profile misses mode.
  Local Notation m := (cache_calls misses mode).
  Local Notation extra := (λ (v : cache_state) e, (integer_extra γ (cache_view v) e ∗ counting ξ v.2)%I).

  Lemma cache_ready key g xs v :
    cache_select g xs v = PythonFrame key ->
    stack_frame_ready (cache_api misses mode) use_bodies m γ cache_heap extra key g xs v.
  Proof.
    unfold cache_select, use_select. case_bool_decide as H; last by case_bool_decide.
    intros [= <-]. destruct H as [-> Hlen].
    destruct xs as [|f [|x [|y ys]]]; try discriminate.
    apply (analyzed_extension cache_view (λ _, True) counter_step (use_api mode)
      (cache_base misses mode) use_bodies cache_select (callbacks (reject_call 7)) γ integer_heap
      (integer_extra γ) (λ v _, counting ξ v.2) tt 10 [f;x] v use_code).
    - iIntros (u t err _ _ Hle) "H". iMod (mono_nat_own_update t.2 Hle with "H") as "[H _]".
      by iFrame.
    - done.
    - done.
    - constructor; [by exists (global_plain [16])|constructor].
    - by apply cache_projects.
    - apply use_services.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state cache_state nat)}.
  Theorem cache_link δ :
    ⊢ call_spec m (physical δ (graph_runtime cache_heap γ id extra))
      (root γ) (stack_call (cache_program misses mode) δ).
  Proof.
    iApply (link_graph_stack cache_select (cache_base misses mode) use_bodies 7 γ cache_heap extra δ).
    - intros f xs v k. apply use_unary.
    - intros v. by exists (global_plain []).
    - by iIntros (v) "$".
    - apply cache_ready.
  Qed.
End Reuse.

Local Definition resources : gFunctors :=
  #[invΣ;objectsΣ nat;ghost_varΣ (machine_state cache_state nat);
    ghost_varΣ (machine_state binding_state nat);mono_natΣ].

Theorem cache_safe misses mode f x k :
  cache_profile misses mode ->
  live (integer_heap EchoInstalled) f -> live (integer_heap EchoInstalled) x ->
  adequate (Λ:=stack_language (cache_program misses mode)) NotStuck
    (Dispatching 10 [f;x] []) ((tt,k),None)
    (λ r σ, σ.2 = pending r ∧ call (cache_calls misses mode) 10 [f;x] (tt,k) r σ.1 ∧
      stack_graph_exit (use_calls mode) integer_heap 10 [f;x] EchoInstalled r EchoInstalled ∧
      k ≤ σ.1.2).
Proof.
  intros Hmode Hf Hx.
  refine (private_stack_safe (cache_program misses mode) (fixed_calls mode)
    (λ _, integer_heap EchoInstalled) resources
    (λ γ _, integer_extra γ EchoInstalled) counting Nat.le 10 [f;x] tt k integer_reserve _ _ _ _ _ _).
  - by apply cache_call_projection.
  - apply integer_closed.
  - constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain [9;11]).
    constructor; first done. by constructor.
  - by iIntros (γ) "H _ Hreserve"; iFrame.
  - apply initial_count.
  - intros Hinv γ ξ δ. by apply cache_link.
Qed.
