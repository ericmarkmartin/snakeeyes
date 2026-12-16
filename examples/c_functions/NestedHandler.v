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
  MixedWP ServiceCallbacks GetterHistory CatchBindings CatchCallbacks CatchContract.
From SnakeEyes.Palladium Require Import NestedCatch NestedCatchRuns NestedCatchWP
  NestedCatchStack NestedCatchProjection NestedCatchServices.

Local Open Scope nat_scope.

(* Every selected arm uses the same implementation of Echo. The error
   reported at a fallback depends on the currently handled identity,
   including inside a nested cleanup. *)
Section Binding.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable active : handler_stack nat.
  Local Notation stack := (catch_stack_c ptr syms).
  Local Notation high := checked_stack.
  Local Notation low := (catch_effective ptr syms).
  Local Notation actual := (catch_context ptr syms).
  Local Notation choose := (method_select (Aux:=list nat) route_guard).
  Local Notation python := (frame_participant catch_interpreter no_frames).
  Local Notation seg := (single_segment catch_interpreter no_frames).
  Local Notation native := (λ t, methods ptr syms log_hold
    (extended_fallback (Aux:=list nat) (rejected_call (call_failure t)))).

  Definition generated_suite_at :=
    suite_stack stack active catch_managers id catch_table inactive_unavailable catch_policy_at.
  Definition generated_effect_at :=
    suite_effect (Name:=string) low actual catch_table inactive_unavailable catch_policy_at active.

  Variable names : list string.
  Variable source : Suite.source string.
  Variable code : Suite.code.
  Variable xs : list nat.
  Hypothesis checked : lower_suite catch_table names (length xs) source = Some code.
  Local Notation public := (suite_effect effective checked_context catch_table inactive_unavailable
    catch_model active names source).
  Local Notation action := (generated_effect_at names source).
  Local Notation job := (generated_suite_at code).

  Theorem generated_suite_runs_at v :
    job_effect (job xs) v None (action xs v) local_pending.
  Proof.
    exact (stack_suite_exact_at stack active catch_managers catch_interpreter
      python seg native catch_table (λ _,choose) inactive_unavailable catch_policy_at
      names source code xs v (frame_returns _ _) (λ _,eq_refl) checked).
  Qed.

  Theorem generated_suite_projects_at :
    projects_answer erase (installed syms) (public xs) (action xs).
  Proof.
    exact (project_suite _ _ _ _ _ _ _ (catch_projection ptr syms) catch_table
      inactive_unavailable inactive_unavailable ltac:(by intros a e v _ [])
      catch_model catch_policy_at (catch_decision_projects syms) active names source code xs checked).
  Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable identity : nat.
  Local Notation resources := (catch_resources syms γ).
  Local Notation rt := (managed_runtime γ η δ catch_public resources active).
  Local Notation visible := (public_state erase (installed syms) rt).
  Local Notation fixed := (list_roots γ (fixed_slots identity catch_table)).
  Local Notation ready := (suite_needs effective checked_context catch_table
    (λ t, statement_services (effective t) catch_table γ catch_heap (catch_extra γ))
    inactive_unavailable catch_model active names source code xs).

  Lemma generated_suite_ready_at v :
    installed syms v -> ready (erase v) ->
    suite_needs low actual catch_table
      (λ t, statement_services (low t) catch_table γ catch_public resources)
      inactive_unavailable catch_policy_at active names source code xs v.
  Proof.
    intros Hv Hready.
    refine (project_suite_services _ _ _ _ _ _ _ (catch_projection ptr syms) catch_table
      inactive_unavailable inactive_unavailable ltac:(by intros a e u _ [])
      catch_model catch_policy_at (catch_decision_projects syms) active names γ catch_heap
      (catch_extra γ) (λ z,⌜installed syms z⌝%I) _ _ _ source code xs v checked Hv Hready).
    - by intros a b _ Hb _; iIntros "_"; iModIntro.
    - by intros z _ (e & t & []).
    - intros t e x z _. apply overlay_match_ready. intros u. by exists (service_update z u).
  Qed.

  Theorem generated_suite_wp_at v :
    installed syms v -> ready (erase v) ->
    ⊢ statement_spec rt (root γ) fixed δ action job xs v.
  Proof.
    intros Hv Hready. iIntros "Hf Hxs Hw".
    iApply (link_direct_suite stack active catch_managers choose catch_interpreter
      python seg native catch_table identity γ η δ catch_public resources names source code xs v
      inactive_unavailable catch_policy_at with "[] [] [] Hf Hxs Hw").
    - apply frame_returns.
    - done.
    - exact checked.
    - by apply generated_suite_ready_at.
    - intros t u r Hr. rewrite (overlay_arguments erase service_fixed unused_managers high stack).
      exact (unused_exit_inputs t (erase u) r Hr).
    - done.
    - apply overlay_direct. by intros.
    - intros which x u. by exists (linked_record 33 (erase u).1).
    - apply (overlay_verdict erase service_fixed _ catch_heap); last apply unused_verdict.
      + by intros.
      + intros [[u l] σ] [[w k] τ] [Hl Hσ] Hw'.
        cbn [fst snd erase] in *. by subst.
    - iApply no_inactive_control.
    - iIntros "!>" (s e x).
      iApply (overlay_invalid_control erase service_fixed γ catch_heap
        (catch_extra γ) (λ z, ⌜installed syms z⌝%I) (catch_model (push_frame (Some e) s)) e x).
      + intros a b Hfixed. iIntros "%Ha". iModIntro. iPureIntro.
        exact (stable_table syms _ _ Ha (fixed_stable _ _ Hfixed)).
      + iApply report_control.
    - iIntros "!>" (t).
      iApply (generated_error_calls route_guard catch_api no_frames (call_failure t)
        ptr syms log_hold γ catch_heap (catch_extra γ) δ catch_arity (λ _ _,eq_refl) with "[]").
      + intros w. unfold call_failure. destruct (visible_handler t) as [e|].
        * by exists 17,(if Nat.eqb e 13 then mark_context FailedGuard w else w).
        * by exists 13,w.
      + by intros [].
      + iApply fallback_control.
  Qed.

  Theorem generated_public_suite_at w :
    ready w -> ⊢ statement_spec visible (root γ) fixed δ public job xs w.
  Proof.
    intros Hready. apply (project_statement_wp erase (installed syms) _ action rt).
    - apply generated_suite_projects_at.
    - intros v Hv Hw. apply generated_suite_wp_at; first done. by rewrite Hw.
  Qed.
End Binding.

(* Previous clients enter with no active exception. *)
Section TopLevel.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation low := (catch_effective ptr syms).
  Local Notation actual := (catch_context ptr syms).
  Definition generated_suite := generated_suite_at ptr syms catch_scope.
  Definition generated_effect := generated_effect_at ptr syms catch_scope.
  Variable names : list string.
  Variable source : Suite.source string.
  Variable code : Suite.code.
  Variable xs : list nat.
  Hypothesis checked : lower_suite catch_table names (length xs) source = Some code.
  Local Notation public := (suite_effect effective checked_context catch_table inactive_unavailable
    catch_model catch_scope names source).
  Local Notation action := (generated_effect names source).
  Local Notation job := (generated_suite code).

  Theorem generated_suite_runs v :
    job_effect (job xs) v None (action xs v) local_pending.
  Proof. exact (generated_suite_runs_at ptr syms catch_scope names source code xs checked v). Qed.

  Theorem generated_suite_projects :
    projects_answer erase (installed syms) (public xs) (action xs).
  Proof. exact (generated_suite_projects_at ptr syms catch_scope names source code xs checked). Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable identity : nat.
  Local Notation resources := (catch_resources syms γ).
  Local Notation rt := (managed_runtime γ η δ catch_public resources catch_scope).
  Local Notation visible := (public_state erase (installed syms) rt).
  Local Notation fixed := (list_roots γ (fixed_slots identity catch_table)).
  Local Notation ready := (suite_needs effective checked_context catch_table
    (λ t, statement_services (effective t) catch_table γ catch_heap (catch_extra γ))
    inactive_unavailable catch_model catch_scope names source code xs).

  Lemma generated_suite_ready v :
    installed syms v -> ready (erase v) ->
    suite_needs low actual catch_table
      (λ t, statement_services (low t) catch_table γ catch_public resources)
      inactive_unavailable catch_policy_at catch_scope names source code xs v.
  Proof. exact (generated_suite_ready_at ptr syms catch_scope names source code xs checked γ v). Qed.

  Theorem generated_suite_wp v :
    installed syms v -> ready (erase v) ->
    ⊢ statement_spec rt (root γ) fixed δ action job xs v.
  Proof. exact (generated_suite_wp_at ptr syms catch_scope names source code xs checked γ η δ identity v). Qed.

  Theorem generated_public_suite w :
    ready w -> ⊢ statement_spec visible (root γ) fixed δ public job xs w.
  Proof. exact (generated_public_suite_at ptr syms catch_scope names source code xs checked γ η δ identity w). Qed.
End TopLevel.
