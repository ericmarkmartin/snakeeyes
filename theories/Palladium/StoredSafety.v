From Stdlib Require Import String ssreflect.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CheckGraph ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Language Binding Lockstep Phases PhaseWP PhaseRuns SequentialWP
  Expression ExpressionEval ExpressionEffects ExpressionFrame FlowCompiler SortServices HandlerAssets ManagerAssets
  StatementSlots WithTailRuns WithTailWP StatementRaise StatementGraph StatementLink StatementConclusion
  NestedCatchWP NestedCatchSafety SuiteSafety CatchHeap CatchHeapWP CatchProgram
  AssignProgram AssignTrace StoredBlock StoredWrite StoredPaths StoredBinding.

Local Open Scope nat_scope.

Definition saved_fixed c := fixed_slots write_identity catch_table ++ caller_pins c.
Definition saved_observed c := saved_confirmation (pinned_release (caller_pins c)).

Lemma saved_services `{!objectsG Σ nat} γ c :
  suite_needs effective checked_context catch_table
    (λ t, statement_services (effective t) catch_table γ catch_heap (catch_extra γ))
    inactive_unavailable catch_model caught write_caught_names save_current write_try
    (saved_inputs c) unlinked.
Proof.
  split; first by apply no_services. intros v u _.
  split; first by apply no_services. intros y w _.
  split; [by apply no_services|by intros; apply no_services].
Qed.

Lemma saved_transfer {State} `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ State}
    γ δ (runtime : link_world -> option nat -> iProp Σ) (job : list nat ->
    sequential_job State (local_result nat nat nat)) c :
  statement_spec runtime (root γ) (list_roots γ (fixed_slots write_identity catch_table))
    δ saved_action job (saved_inputs c) unlinked -∗
  statement_spec runtime (root γ) (list_roots γ (saved_fixed c))
    δ (saved_observed c) job (saved_inputs c) unlinked.
Proof.
  iIntros "Hjob Hfixed Hxs Hw".
  iEval (rewrite /saved_fixed list_roots_app) in "Hfixed".
  iPoseProof (wp_stored effective checked_context inactive_unavailable catch_model caught write_block
    write_hints (pinned_release (caller_pins c)) (λ _,None) (saved_inputs c) unlinked write_try
    (caller_pins c) compact_checked (pinned_quiet _) (write_guarded c) γ δ runtime
    (list_roots γ (fixed_slots write_identity catch_table)) job with "Hjob") as "H".
  iApply (sequential_wand with "(H Hfixed Hxs Hw)").
  iIntros (out) "H". iDestruct "H" as (u Hact) "(Hf & Hys & Hr & Hrt)".
  iExists u. rewrite /saved_fixed list_roots_app. by iFrame.
Qed.

Section Closed.
  Variable c : write_case.
  Local Notation initial := (saved_inputs c).
  Local Notation job := (saved_job initial).
  Local Notation reply := (saved_reply c).
  Local Notation after := (write_after c).

  Theorem saved_finishes out σ :
    job_finishes job (unlinked,None) out σ <->
    out = reply ∧ σ = (after,local_pending out).
  Proof.
    exact (statement_conclusion _ _ _ _ _ (save_result c) (saved_runs c) out σ).
  Qed.

  Theorem lexical_result mode post :
    run_routes (effective caught) (λ _,None) catch_table mode write_routes
      (body_inputs initial) unlinked post <->
    post (tagged_exit ObjectValue (write_attempt c)) after.
  Proof.
    rewrite (paired_routes c _ (pinned_quiet (caller_pins c))).
    have Hout : saved_observed c initial unlinked reply after.
    { by apply (confirms_saved c _ (pinned_quiet (caller_pins c))). }
    have Hrun : job_finishes job (unlinked,None) reply (after,local_pending reply).
    { by apply saved_finishes. }
    have Hexact out t : job_finishes job (unlinked,None) out (t,local_pending out) ->
        out = reply ∧ t = after.
    { rewrite saved_finishes. by intros [-> [= ->]]. }
    destruct mode.
    - split.
      + intros (out & t & [_ Hpath] & Hpost). by apply Hexact in Hpath as [-> ->].
      + intros Hpost. exists reply,after. by split; first exact (conj (proj1 Hout) Hrun).
    - split.
      + intros [_ Hall]. exact (Hall _ _ (conj (proj1 Hout) Hrun)).
      + intros Hpost. split; first apply saved_progress.
        intros out t [_ Hpath]. by apply Hexact in Hpath as [-> ->].
  Qed.

  Theorem guarded_saved_safe :
    adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (unlinked,None)
      (statement_observation caught catch_heap [] (saved_fixed c) reply after).
  Proof.
    apply (statement_safe_result _ _ _ _ _ _ _ _ _
      (confirms_saved c _ (pinned_quiet (caller_pins c)))).
    apply (statement_graph_safe caught catch_heap [] (saved_fixed c) initial
      (saved_observed c) job unlinked fixture_resources catch_extra []).
    - apply catch_closed.
    - apply check_roots_exact. by destruct c as [[] [] []]; vm_compute.
    - by iIntros (γ) "$ _ _".
    - intros Hinv γ η δ.
      iApply (saved_transfer γ δ _ saved_job c with "[]").
      iApply (checked_suite_wp_at γ η δ caught write_identity write_caught_names
        save_current write_try initial unlinked compact_checked (saved_services γ c)).
  Qed.
End Closed.
