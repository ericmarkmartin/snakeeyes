From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackFailure Expression ExpressionFrame
  FrameControl Segment InlineExpression ManagerStack ManagerAssets ManagerSimple
  SavedGlobalModel SortServices Phases PhaseWP StatementSlots WithTailWP StatementRuns
  StatementRaise StatementRaiseWP StatementLink CatchSource CatchDecision CatchStack CatchTyping
  CatchLink CatchHeap CatchHeapWP CatchProgram CatchResult DirectManagers.

Local Open Scope nat_scope.

(* No methods or descriptors are needed by this program. The
   common statement interface still supports manager statements. *)
Lemma unused_verdict : verdict_ready unused_managers catch_heap.
Proof. apply declining_verdict. Qed.

Lemma unused_exit_inputs s :
  exit_inputs_ready catch_heap (checked_context s) 12.
Proof.
  apply direct_exit_inputs.
  - intros w. by exists (global_plain []).
  - intros w e _. exists child_class. unfold error_type. by repeat case_bool_decide.
Qed.

Lemma guard_ready x w : match_ready (catch_model caught) 13 x w.
Proof. split; first done. intros _. by exists 16,(mark_context InvalidType w). Qed.

Section Readiness.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation services :=
    (λ s, statement_services (effective s) catch_table γ catch_heap (catch_extra γ)).

  Lemma catch_ready c :
    try_needs effective checked_context catch_table services inactive_unavailable
      catch_model catch_scope catch_names catch_source catch_code (catch_args c) unlinked.
  Proof.
    split; first by apply no_services.
    intros ys e u Hrun. apply (protected_call c) in Hrun as [[= -> Hreply] ->].
    have He : e = 13 by destruct c; inversion Hreply. subst e.
    split; first by apply no_services.
    split; first by intros; apply guard_ready.
    split; first by intros; apply no_services.
    intros v _. split; first by apply no_services.
    split; first by intros; apply guard_ready.
    split; [by intros; apply no_services|done].
  Qed.
End Readiness.

Section Link.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state link_world nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation rt := (managed_runtime γ η δ catch_heap (catch_extra γ) catch_scope).
  Local Notation fixed := (list_roots γ (fixed_slots catch_identity catch_table)).

  Lemma checked_handler_wp identity (names : list string) source code xs w :
    check_try catch_table names (length xs) source = Some code ->
    try_needs effective checked_context catch_table
      (λ s, statement_services (effective s) catch_table γ catch_heap (catch_extra γ))
      inactive_unavailable catch_model catch_scope names source code xs w ->
    let code_refs := list_roots γ (fixed_slots identity catch_table) in
    code_refs -∗ list_roots γ xs -∗ rt w None -∗
    job_wp δ (catch_stack checked_stack catch_scope unused_managers id catch_table
      inactive_unavailable catch_model code xs)
      (statement_post rt (root γ) code_refs
        (try_effect effective checked_context catch_table inactive_unavailable
          catch_model catch_scope names source) xs w).
  Proof.
    intros Hchecked Hneeded code_refs. iIntros "Hf Hxs Hw".
    iApply (link_direct_try checked_stack catch_scope unused_managers route_guard catch_api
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
    - iIntros "!>" (e x). iApply report_control.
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

  Theorem checked_catch_wp c :
    fixed -∗ list_roots γ (catch_args c) -∗ rt unlinked None -∗
    job_wp δ (catch_job (catch_args c))
      (statement_post rt (root γ) fixed catch_action (catch_args c) unlinked).
  Proof.
    exact (checked_handler_wp catch_identity catch_names catch_source catch_code
      (catch_args c) unlinked catch_checked (catch_ready γ c)).
  Qed.
End Link.
