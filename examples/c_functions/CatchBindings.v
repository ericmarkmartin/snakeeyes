From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Interop
  NativeExamples CallStack CallExecution Participants Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackFailure Expression
  ExpressionFrame ExpressionProduct FrameControl FrameSteps FrameProjection FrameProducts
  ManagerStack ManagerSimple ManagerAssets ManagerLink ManagerProjection ManagerSimulation
  Phases PhaseWP ManagerJobs ManagerControl PublicBinding Segment InlineExpression
  StatementSlots Statements StatementCheck StatementRuns WithTailRuns WithTailWP
  StatementTyping StatementLink StatementProjection StatementServices StatementGraph
  StatementRaise StatementRaiseWP CatchDecision CatchSource CatchTyping CatchStack
  CatchOverlay CatchProjection CatchServices CatchLink CatchHeap CatchHeapWP CatchProgram CatchReady.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedWP ServiceCallbacks GetterHistory CatchCallbacks.

From SnakeEyes.Examples.CFunctions Require Export GeneratedHandler.

Local Open Scope nat_scope.
Definition catch_memory := ((link_world * list nat) * state)%type.
Definition catch_interpreter := extended_api (Aux:=list nat) catch_api.
Definition catch_managers :=
  overlay_manager (V:=catch_memory) erase service_fixed unused_managers.
Definition catch_policy_at t :=
  overlay_policy (V:=catch_memory) erase service_fixed (catch_model t).
Definition catch_stack_c ptr syms t :=
  generated_methods route_guard catch_api no_frames
    (rejected_call (call_failure t)) ptr syms log_hold.

Lemma catch_arity f xs w k : route_guard f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  unfold route_guard. case_bool_decide as Hsel; last discriminate.
  destruct Hsel as [_ Hlen]. destruct xs as [|x [|y l]]; try discriminate. by exists x.
Qed.

Section Binding.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (catch_stack_c ptr syms).
  Local Notation m t := (stack_semantics (p t)).
  Local Notation fail t := (rejected_call (call_failure t)).
  Definition catch_effective t := replace_calls catch_interpreter (call (m t)).
  Definition catch_context t := stack_context p t catch_managers.
  Definition catch_effect :=
    try_effect (Name:=string) catch_effective catch_context catch_table inactive_unavailable
      catch_policy_at catch_scope.
  Definition catch_procedure :=
    catch_stack p catch_scope catch_managers id catch_table inactive_unavailable catch_policy_at.
  Definition catch_concrete := catch_effect catch_names catch_source.
  Definition catch_generated := catch_procedure catch_code.

  Theorem catch_checked_runs names source code xs v :
    check_try catch_table names (length xs) source = Some code ->
    job_effect (catch_procedure code xs) v None (catch_effect names source xs v) local_pending.
  Proof.
    intros Hcheck.
    exact (generated_handler_runs route_guard catch_api no_frames (λ t, fail t)
      ptr syms log_hold unused_managers catch_model catch_scope catch_table
      names source code xs Hcheck v).
  Qed.

  Theorem catch_generated_runs c v :
    job_effect (catch_generated (catch_args c)) v None (catch_concrete (catch_args c) v) local_pending.
  Proof.
    exact (catch_checked_runs catch_names catch_source catch_code (catch_args c) v catch_checked).
  Qed.

  Lemma catch_projection :
    scope_projection erase (installed syms)
      (λ v t : catch_memory, v.1.2 = t.1.2 ∧ v.2 = t.2)
      effective catch_effective checked_context catch_context.
  Proof.
    exact (generated_scope route_guard catch_api no_frames (λ t, fail t)
      ptr syms log_hold unused_managers catch_arity (λ _ _,eq_refl)).
  Qed.

  Lemma catch_decision_projects t e x :
    projects_answer erase (installed syms) (decide_catch (catch_model t) e x)
      (decide_catch (catch_policy_at t) e x).
  Proof.
    apply project_decision. intros v u Hlink Hfixed.
    exact (stable_table syms _ _ Hlink (fixed_stable _ _ Hfixed)).
  Qed.

  Theorem catch_checked_projects names source code xs :
    check_try catch_table names (length xs) source = Some code ->
    projects_answer erase (installed syms)
      (try_effect effective checked_context catch_table inactive_unavailable
        catch_model catch_scope names source xs) (catch_effect names source xs).
  Proof.
    intros Hcheck.
    exact (generated_handler_projects route_guard catch_api no_frames (λ t, fail t)
      ptr syms log_hold unused_managers catch_model catch_scope catch_table names source
      code xs catch_arity (λ _ _,eq_refl) Hcheck).
  Qed.

  Theorem catch_projects c :
    projects_answer erase (installed syms) (catch_action (catch_args c))
      (catch_concrete (catch_args c)).
  Proof.
    exact (catch_checked_projects catch_names catch_source catch_code (catch_args c) catch_checked).
  Qed.
End Binding.
