From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack CheckGraph.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Language Binding Lockstep Expression ExpressionFrame
  ExpressionEffects ExpressionEval FlowCompiler ManagerAssets Phases PhaseRuns PhaseWP
  PublicBinding StatementRaise StatementSlots WithTailRuns WithTailWP StatementLink StatementGraph
  CatchHeap CatchHeapWP CatchProgram AssignProgram StoredWrite StoredPaths StoredSafety StoredExecution StoredPlan StoredChoices StoredSelect StoredSelectWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  CatchBindings CatchContract ManagerBounds CompiledHistory NestedHandler SuiteClient
  WriteHistory MixedPrograms NestedSafety StoredClient.

Local Open Scope nat_scope.

Section Client.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : write_case.
  Local Notation args := (saved_inputs c).
  Local Notation program := (generated_suite_at ptr syms caught write_try).
  Local Notation job := (program args).
  Local Notation action := (generated_effect_at ptr syms caught write_caught_names save_current).
  Local Notation reply := (saved_reply c).
  Local Notation after := (write_after c).

  Local Notation pins := (write_needs c).
  Local Notation fixed := (fixed_slots write_identity catch_table).
  Local Notation confirmation := (saved_confirmation (pinned_release pins)).
  Local Notation selected := (chosen_write c).

  (* The implementation keeps the ownership computed by the analysis.
     For a transform that must raise, this no longer assumes that the
     overwritten formal has an independent caller reference. *)
  Theorem inferred_slot_binding `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
      !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)} γ η δ :
    let rt := managed_runtime γ η δ catch_public (catch_resources syms γ) caught in
    ⊢ statement_spec (public_state erase (installed syms) rt) (root γ)
      (list_roots γ fixed ∗ list_roots γ pins) δ confirmation program args unlinked.
  Proof.
    intros rt. iApply (wp_selected_slots effective checked_context inactive_unavailable
      catch_model caught write_block write_hints write_rules pins (pinned_release pins)
      (λ _,None) γ δ _ (list_roots γ fixed) (generated_suite_at ptr syms caught)
      write_try args unlinked selected (checked_forwarding _) (pinned_quiet _)).
    iApply (generated_public_suite_at ptr syms caught write_caught_names save_current
      write_try args compact_checked γ η δ write_identity unlinked (saved_services γ c)).
  Qed.

  Variable log : list nat.
  Variable σ : state.
  Local Notation start := ((unlinked,log),σ).
  Local Notation trace := (save_history ptr syms c log).
  Local Notation runs := (generated_suite_runs_at ptr syms caught write_caught_names
    save_current write_try args compact_checked start).
  Hypothesis Hlink : linked syms σ.

  Lemma inferred_slot_safe :
    adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (start,None)
      (observed_history reply after (update_log c log) σ caught catch_heap pins fixed).
  Proof.
    apply (history_safe syms _ job _ _ _ _ _ _ trace σ Hlink).
    apply (statement_graph_safe caught catch_public pins fixed args
      action job start compiled_resources (catch_resources syms) []).
    - apply catch_closed.
    - apply check_roots_exact. by destruct c as [[] [] []]; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ.
      pose proof (generated_suite_wp_at (Σ:=compiled_resources) ptr syms caught write_caught_names
        save_current write_try args compact_checked γ η δ write_identity start Hlink
        (saved_services γ c)) as Hwp.
      iIntros "Hf Hxs Hw". iApply (Hwp with "Hf Hxs Hw").
  Qed.
End Client.

(* Relate both possible and required outcomes of the chosen plan to
   the actual generated callbacks. The public relation forgets the
   private C state. Adequacy additionally records the call history. *)
Theorem inferred_echo_verified c :
  let xs := saved_inputs c in
  let pins := write_needs c in
  let job := generated_suite_at handles symbols_here caught write_try xs in
  let start := (((unlinked,[]),initial_c),None) in
  prepare_slots write_block write_hints write_rules xs = Some (write_try,pins) ∧
  (∀ mode post,
    plan_observation write_block write_hints xs effective caught (pinned_release pins)
      (λ _,None) (StoreSlots write_try) mode unlinked post <->
    slot_observation mode (block_progress effective caught write_block write_hints xs unlinked)
      (observed_slots handles symbols_here c [] initial_c) post) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) start
    (observed_history (saved_reply c) (write_after c) (update_log c [])
      initial_c caught catch_heap pins (fixed_slots write_identity catch_table)).
Proof.
  intros xs pins job start. split; first exact (prepared_write c). split.
  - intros mode post.
    rewrite -(selection_sound _ _ _ _ _ effective checked_context inactive_unavailable
      catch_model caught (pinned_release pins) (λ _,None) _ _ _ _
      (chosen_write c) (conj (checked_forwarding _) (pinned_quiet pins))).
    rewrite -(straight_preserves _ (λ _,None)).
    rewrite (compile_routine _ _ _ _ _ _ _ _ (lexical_checked c)).
    exact (compiled_slot_routes handles symbols_here c [] initial_c methods_linked
      (empty_capacity 1 ltac:(by vm_compute)) mode post).
  - exact (inferred_slot_safe handles symbols_here c [] initial_c methods_linked).
Qed.
