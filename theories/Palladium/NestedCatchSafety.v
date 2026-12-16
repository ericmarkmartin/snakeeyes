From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackFailure Expression ExpressionFrame
  FrameControl Segment InlineExpression ManagerStack ManagerAssets ManagerSimple
  SavedGlobalModel SortServices Phases PhaseWP StatementSlots WithTailWP StatementRuns
  StatementRaise StatementRaiseWP StatementLink CatchSource CatchDecision CatchStack CatchTyping
  CatchLink CatchHeap CatchHeapWP CatchProgram CatchResult DirectManagers.

From SnakeEyes.Palladium Require Import Lockstep PhaseRuns WithTailRuns StatementConclusion StatementGraph
  StatementFinally CatchReady CatchGuards NestedCatch NestedCatchRuns NestedCatchWP
  NestedCatchStack NestedCatchProgram NestedCatchTrace.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Section Readiness.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation services :=
    (λ s, statement_services (effective s) catch_table γ catch_heap (catch_extra γ)).

  Lemma layered_ready mode kind :
    suite_needs effective checked_context catch_table services inactive_unavailable
      catch_model catch_scope layered_names (layered_source mode)
      (layered_code mode) (layered_args kind) unlinked.
  Proof.
    split; first by apply no_services.
    intros ys e u Hraise. apply (first_throws kind) in Hraise as [[= -> [= ->]] ->].
    split; first by apply no_services.
    split; first by intros; apply guard_ready.
    split; last done. intros v Htest.
    apply (target_exact_for layered_names (layered_args kind)
      "echo" "first" 8 31 eq_refl eq_refl) in Htest as [_ ->].
    split.
    - split; first by apply no_services.
      intros zs e t Hraise. apply (second_throws kind) in Hraise as [[= -> [= ->]] ->].
      split; first by apply no_services.
      split; first by intros x w _; split; [done|intros _; exists 16,w].
      split; [by intros; apply no_services|done].
    - intros zs prior t Hrun. apply (choose_inner kind) in Hrun as [[= -> ->] ->].
      destruct mode; first by apply no_services.
      by apply (raise_active _ _ _ (cleanup_active kind)), restored_for_cleanup.
  Qed.
End Readiness.

Section Link.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state link_world nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Section StartingStack.
    Variable active : handler_stack nat.
    Local Notation rt := (managed_runtime γ η δ catch_heap (catch_extra γ) active).

    Lemma checked_suite_wp_at identity (names : list string) source code xs w :
      lower_suite catch_table names (length xs) source = Some code ->
      suite_needs effective checked_context catch_table
        (λ s, statement_services (effective s) catch_table γ catch_heap (catch_extra γ))
        inactive_unavailable catch_model active names source code xs w ->
      let code_refs := list_roots γ (fixed_slots identity catch_table) in
      code_refs -∗ list_roots γ xs -∗ rt w None -∗
      job_wp δ (suite_stack checked_stack active unused_managers id catch_table
        inactive_unavailable catch_model code xs)
        (statement_post rt (root γ) code_refs
          (suite_effect effective checked_context catch_table inactive_unavailable
            catch_model active names source) xs w).
    Proof.
      intros Hchecked Hneeded code_refs. iIntros "Hf Hxs Hw".
      iApply (link_direct_suite checked_stack active unused_managers route_guard catch_api
        (frame_participant catch_api no_frames) (single_segment catch_api no_frames)
        (λ s, callbacks (rejected_call (call_failure s))) catch_table identity γ η δ
        catch_heap (catch_extra γ) names source code xs w
        inactive_unavailable catch_model with "[] [] [] Hf Hxs Hw").
      - apply frame_returns.
      - done.
      - exact Hchecked.
      - exact Hneeded.
      - apply unused_exit_inputs.
      - done.
      - by intros.
      - intros which x u. by exists (linked_record 33 u.1).
      - apply unused_verdict.
      - iApply no_inactive_control.
      - iIntros "!>" (s e x). iApply report_control.
      - iIntros "!>" (s).
        iApply (link_error_stack route_guard catch_api no_frames (call_failure s)
          γ catch_heap (catch_extra γ) δ with "[]").
        + intros f ys u k. unfold route_guard. case_bool_decide as Hsel; last discriminate.
          destruct Hsel as [_ Hlen]. destruct ys as [|x [|y l]]; try discriminate.
          by exists x.
        + intros u. unfold call_failure. destruct (visible_handler s) as [e|].
          * by exists 17,(if Nat.eqb e 13 then mark_context FailedGuard u else u).
          * by exists 13,u.
        + by intros [].
        + iApply fallback_control.
    Qed.
  End StartingStack.

  Local Notation rt := (managed_runtime γ η δ catch_heap (catch_extra γ) catch_scope).

  Lemma checked_suite_wp identity (names : list string) source code xs w :
    lower_suite catch_table names (length xs) source = Some code ->
    suite_needs effective checked_context catch_table
      (λ s, statement_services (effective s) catch_table γ catch_heap (catch_extra γ))
      inactive_unavailable catch_model catch_scope names source code xs w ->
    let code_refs := list_roots γ (fixed_slots identity catch_table) in
    code_refs -∗ list_roots γ xs -∗ rt w None -∗
    job_wp δ (suite_stack checked_stack catch_scope unused_managers id catch_table
      inactive_unavailable catch_model code xs)
      (statement_post rt (root γ) code_refs
        (suite_effect effective checked_context catch_table inactive_unavailable
          catch_model catch_scope names source) xs w).
  Proof. exact (checked_suite_wp_at catch_scope identity names source code xs w). Qed.

End Link.

Local Notation job mode kind := (layered_program mode (layered_args kind)).
Local Notation fixed mode := (fixed_slots (layered_identity mode) catch_table).
Local Notation machine mode kind := (sequential_language (job_machine (job mode kind))).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].
Definition layered_observation mode kind :=
  statement_observation catch_scope catch_heap [] (fixed mode)
    (layered_result mode kind) layered_after.

Theorem layered_finishes mode kind out σ :
  job_finishes (job mode kind) (unlinked,None) out σ <->
    out = layered_result mode kind ∧ σ = (layered_after,local_pending out).
Proof.
  apply (statement_conclusion _ _ _ _ _ (layered_exact mode kind)).
  apply (stack_suite_exact_at checked_stack catch_scope unused_managers catch_api
    (frame_participant catch_api no_frames) (single_segment catch_api no_frames)
    (λ s, callbacks (rejected_call (call_failure s))) catch_table
    (λ _,route_guard) inactive_unavailable catch_model layered_names (layered_source mode)
    (layered_code mode) (layered_args kind) unlinked
    (frame_returns _ _) (λ _,eq_refl) (layered_checked mode)).
Qed.

Theorem layered_verified mode kind :
  job_finishes (job mode kind) (unlinked,None) (layered_result mode kind)
    (layered_after,local_pending (layered_result mode kind)) ∧
  adequate (Λ:=machine mode kind) NotStuck (job_start (job mode kind))
    (unlinked,None) (layered_observation mode kind).
Proof.
  split; first by apply layered_finishes.
  apply (statement_safe_result _ _ _ _ _ _ _ _ _ (layered_exact mode kind)).
  apply (statement_graph_safe catch_scope catch_heap [] (fixed mode) (layered_args kind)
    (layered_action mode) (job mode kind) unlinked resources catch_extra []).
  - apply catch_closed.
  - apply check_roots_exact. by destruct mode,kind; vm_compute.
  - by iIntros (γ) "$ _ _".
  - intros Hinv γ η δ. exact (checked_suite_wp γ η δ (layered_identity mode) layered_names
      (layered_source mode) (layered_code mode) (layered_args kind) unlinked (layered_checked mode)
      (layered_ready γ mode kind)).
Qed.

(* Both targets have disappeared. The returned object or pending error
   keeps its own root. Re-raising 13 does not reverse the context edge. *)
Corollary layered_cleared mode kind ys out w pending :
  job_finishes (job mode kind) (unlinked,None) (ys,out) (w,pending) ->
  ys = layered_args kind ∧ 13 ∉ ys ∧ 17 ∉ ys ∧
  context_of w 17 = Some 13 ∧ context_of w 13 = None ∧
  match out with
  | Returned x => x = 17 ∧ pending = None
  | Raised e => pending = Some e ∧ e = cleanup_active kind
  end.
Proof.
  intros H. apply layered_finishes in H as [[= -> ->] [= -> ->]].
  split; first done. split_and!.
  - apply (proj1 (bool_decide_eq_true _)). by destruct kind.
  - apply (proj1 (bool_decide_eq_true _)). by destruct kind.
  - done.
  - done.
  - by destruct mode,kind.
Qed.
