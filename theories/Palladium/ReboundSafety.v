From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects CheckGraph ExceptionStack
  ContextManager Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Binding ExpressionFrame FrameChecked
  FrameControl Segment InlineExpression StackProgram ManagerStack ManagerAssets ManagerSimple
  SavedGlobalModel SortServices Phases PhaseRuns ManagerJobs PhaseWP HandlerAssets ScopedCompletion
  StatementSlots WithTailRuns WithTailWP StatementRuns StatementRaise StatementRaiseWP
  StatementLink StatementGraph StatementConclusion CatchSource CatchDecision CatchStack
  CatchTyping CatchLink CatchHeap CatchProgram ReboundProgram ReboundEffects ReboundTrace.

Local Open Scope nat_scope.
Local Notation fixed := (fixed_slots rebound_id catch_table).
Local Notation native := (callbacks (W:=link_world) (reject_call 13)).

Lemma rebound_arguments suppress t :
  exit_inputs_ready rebound_heap (rebound_model suppress t) 12.
Proof.
  intros w [x|e] Hlive.
  - apply check_roots_exact. by vm_compute.
  - change (Forall (live (rebound_heap w)) [error_type e;e;12]).
    constructor.
    + exists child_class. unfold error_type. by repeat case_bool_decide.
    + constructor; first done. constructor; [by exists (global_plain [])|done].
Qed.

Lemma rebound_truth suppress : verdict_ready (rebound_config suppress) rebound_heap.
Proof.
  intros e obj w _. split; first by exists (Returned (Nat.eqb obj 13 && suppress)),w.
  by intros r t [-> ->].
Qed.

Lemma rebound_frames key f xs w :
  rebound_route f xs w = PythonFrame key ->
  check_frame (rebound_bodies key) (length xs) = true ∧
    Forall (live (rebound_heap w)) (body_roots (rebound_bodies key)).
Proof.
  intros Hsel. apply rebound_python in Hsel.
  destruct key; destruct Hsel as [-> Hargs]; split; try by rewrite Hargs.
  all: apply check_roots_exact; by vm_compute.
Qed.

Section Services.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable suppress : bool.
  Local Notation empty := (λ _ : link_world, (emp%I : iProp Σ)).
  Local Notation needs :=
    (λ s, statement_services (rebound_api s) catch_table γ rebound_heap empty).

  Lemma rebound_ready w :
    try_needs rebound_api (rebound_model suppress) catch_table needs inactive_unavailable
      rebound_policy catch_scope rebound_names rebound_source rebound_code rebound_args w.
  Proof.
    split; first by apply no_services.
    intros ys e u Hrun. apply (rebound_protected suppress w) in Hrun as [[= -> [= ->]] ->].
    split; first by apply no_services.
    split.
    - intros x z _. split; first done. intros _. by exists 16,z.
    - split; last done. intros z _. split; last by intros; apply no_services.
      split; first by apply no_services. intros saved x v _.
      split; first by apply (raise_active _ _ _ 13).
      by intros; apply no_services.
  Qed.

  Context `{!ghost_mapG Σ nat (handler_stack nat), !invGS Σ,
    !ghost_varG Σ (machine_state link_world nat)}.
  Variable η δ : gname.
  Local Notation rt := (managed_runtime γ η δ rebound_heap empty catch_scope).

  Theorem rebound_wp w :
    list_roots γ fixed -∗ list_roots γ rebound_args -∗ rt w None -∗
    job_wp δ (rebound_job suppress)
      (statement_post rt (root γ) (list_roots γ fixed) (rebound_action suppress) rebound_args w).
  Proof.
    iIntros "Hf Hxs Hw".
    iApply (link_direct_try rebound_stack catch_scope (rebound_config suppress) rebound_route
      catch_api (frame_participant catch_api rebound_bodies) (single_segment catch_api rebound_bodies)
      (λ _,native) catch_table rebound_id γ η δ rebound_heap empty rebound_names rebound_source
      rebound_code rebound_args w inactive_unavailable rebound_policy with "[] [] [] Hf Hxs Hw").
    - apply frame_returns.
    - done.
    - apply rebound_checked.
    - apply rebound_ready.
    - apply rebound_arguments.
    - done.
    - apply rebound_direct.
    - intros which x v. by exists (linked_record 33 v.1).
    - apply rebound_truth.
    - iApply no_inactive_control.
    - iIntros "!>" (e x). iApply reserved_control. intros v. by exists (linked_record 33 v.1).
    - iIntros "!>" (s).
      iApply (link_graph_stack rebound_route catch_api rebound_bodies 13 γ rebound_heap
        (λ v _,empty v) δ rebound_unary).
      + intros v. by exists (linked_record 31 false).
      + by iIntros (v) "$".
      + intros key f xs v Hsel. destruct (rebound_frames _ _ _ _ Hsel) as [Hok Hlive].
        by apply checked_on_stack.
  Qed.
End Services.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].

Lemma rebound_job_runs suppress w :
  job_effect (rebound_job suppress) w None (rebound_action suppress rebound_args w) local_pending.
Proof.
  exact (stack_try_exact rebound_stack catch_scope (rebound_config suppress) rebound_route
    catch_api (frame_participant catch_api rebound_bodies) (single_segment catch_api rebound_bodies)
    (λ _,native) catch_table inactive_unavailable rebound_policy rebound_names rebound_source
    rebound_code rebound_args w (frame_returns _ _) (λ _,eq_refl) rebound_checked).
Qed.

Theorem rebound_verified suppress :
  let job := rebound_job suppress in
  let out := rebound_result suppress in
  job_finishes job (unlinked,None) out (unlinked,local_pending out) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job)
    (unlinked,None) (statement_observation catch_scope rebound_heap [] fixed out unlinked).
Proof.
  intros job out. split.
  - apply (rebound_job_runs suppress unlinked).
    exists unlinked. split; last done. by apply rebound_exact.
  - apply (statement_safe_result _ _ _ _ _ _ _ _ _ (rebound_exact suppress unlinked)).
    apply (statement_graph_safe catch_scope rebound_heap [] fixed rebound_args
      (rebound_action suppress) job unlinked resources (λ _ _,emp%I) []).
    + apply rebound_closed.
    + apply check_roots_exact. by vm_compute.
    + by iIntros (γ) "_ _ _".
    + intros Hinv γ η δ. apply rebound_wp.
Qed.
