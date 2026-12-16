From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack CheckGraph.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Language Binding Lockstep Expression ExpressionFrame
  ExpressionEffects ExpressionEval FlowCompiler ManagerAssets Phases PhaseRuns PhaseWP
  PublicBinding StatementSlots WithTailRuns WithTailWP StatementLink StatementGraph
  CatchHeap CatchHeapWP CatchProgram AssignProgram StoredWrite StoredPaths StoredSafety StoredExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  CatchBindings CatchContract ManagerBounds CompiledHistory NestedHandler SuiteClient
  WriteHistory MixedPrograms NestedSafety.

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

  (* The generated Echo, with the earlier exception still active,
     satisfies the same lexical block postcondition. *)
  Theorem compiled_slot_binding `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
      !invGS Σ, !ghost_varG Σ (machine_state catch_memory nat)} γ η δ :
    let rt := managed_runtime γ η δ catch_public (catch_resources syms γ) caught in
    ⊢ statement_spec (public_state erase (installed syms) rt) (root γ) (list_roots γ (saved_fixed c))
      δ (saved_observed c) program args unlinked.
  Proof.
    intros rt. iApply (saved_transfer γ δ _ program c).
    iApply (generated_public_suite_at ptr syms caught write_caught_names save_current
      write_try args compact_checked γ η δ write_identity unlinked (saved_services γ c)).
  Qed.

  Variable log : list nat.
  Variable σ : state.
  Local Notation start := ((unlinked,log),σ).
  Local Notation trace := (save_history ptr syms c log).
  Local Notation runs := (generated_suite_runs_at ptr syms caught write_caught_names
    save_current write_try args compact_checked start).
  Local Notation fixed := (fixed_slots write_identity catch_table).
  Hypothesis Hlink : linked syms σ.

  Theorem compiled_slot_exit out v pending :
    job_finishes job (start,None) out (v,pending) ->
    out = reply ∧ pending = local_pending out ∧ v.1 = (after,update_log c log) ∧
    preserved σ v.2 ∧ saved_observed c args unlinked out (erase v).
  Proof.
    intros Hrun. apply runs in Hrun as (t & Hstep & [= <- ->]).
    destruct v as [v τ]. destruct (proj1 (trace σ Hlink) _ _ _ Hstep) as [-> [-> Hp]].
    split; first done. split; first done. split; first done. split; first done.
    by apply (confirms_saved c _ (pinned_quiet (caller_pins c))).
  Qed.

  Theorem compiled_slot_safe :
    adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (start,None)
      (observed_history reply after (update_log c log) σ caught catch_heap (caller_pins c) fixed).
  Proof.
    apply (history_safe syms _ job _ _ _ _ _ _ trace σ Hlink).
    apply (statement_graph_safe caught catch_public (caller_pins c) fixed args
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

  (* Hide the trace and actual C state only after the mixed machine
     returns. The exact history above still applies to every witness. *)
  Definition observed_slots out t :=
    ∃ final τ, job_finishes job (start,None) out (((t,final),τ),local_pending out).

  Theorem compiled_slot_routes :
    capacity σ 1 -> ∀ mode post,
    run_routes (effective caught) (λ _,None) catch_table mode write_routes
      (body_inputs args) unlinked post <->
    slot_observation mode (block_progress effective caught write_block write_hints args unlinked)
      observed_slots post.
  Proof.
    intros Hroom mode post.
    destruct (history_finishes syms _ job _ _ _ _ _ _ trace σ Hlink runs Hroom) as (τ & Hrun & _).
    have Hexact out t : observed_slots out t -> out = reply ∧ t = after.
    { intros (final & state' & Hstep).
      by apply compiled_slot_exit in Hstep as [-> [_ [[= -> _] _]]]. }
    have Hobs : observed_slots reply after by exists (update_log c log),τ.
    rewrite lexical_result. destruct mode.
    - split.
      + intros Hpost. by exists reply,after.
      + intros (out & t & Hpath & Hpost). by apply Hexact in Hpath as [-> ->].
    - split.
      + intros Hpost. split; first apply saved_progress.
        intros out t Hpath. by apply Hexact in Hpath as [-> ->].
      + intros [_ Hall]. exact (Hall _ _ Hobs).
  Qed.
End Client.

(* Run the verified function table. One available scratch slot is a
   sufficient capacity bound for a witness, even across four calls. *)
Theorem stored_echo_verified c :
  let job := generated_suite_at handles symbols_here caught write_try (saved_inputs c) in
  let start := (((unlinked,[]),initial_c),None) in
  (∀ mode post,
    run_routes (effective caught) (λ _,None) catch_table mode write_routes
      (body_inputs (saved_inputs c)) unlinked post <->
    slot_observation mode
      (block_progress effective caught write_block write_hints (saved_inputs c) unlinked)
      (observed_slots handles symbols_here c [] initial_c) post) ∧
  adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) start
    (observed_history (saved_reply c) (write_after c) (update_log c [])
      initial_c caught catch_heap (caller_pins c) (fixed_slots write_identity catch_table)).
Proof.
  split.
  - exact (compiled_slot_routes handles symbols_here c [] initial_c methods_linked
      (empty_capacity 1 ltac:(by vm_compute))).
  - exact (compiled_slot_safe handles symbols_here c [] initial_c methods_linked).
Qed.
