From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionFields ExceptionStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseWP PhaseRuns HandlerAssets
  Segment FrameControl ScopedCompletion StatementSlots StatementLink WithTailRuns
  CatchStack CatchHeap CatchHeapWP CatchProgram CatchReady CatchLocal CatchLocalSafety
  CaptureReport CaptureStatement CatchReport ClearStatement BoundReport.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  MixedPrograms NestedSafety CatchBindings CatchContract CatchLocalHistory
  ContextBinding ContextCapture ReadContextSafety ClearBinding ContextRemoval.

Local Open Scope nat_scope.
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state catch_memory nat); handlersΣ nat].

Section Verification.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable reader get writer clear : addr.
  Variable c : bound_case.
  Variable log : list nat.
  Variable σ : state.
  Hypothesis Hmethods : linked syms σ.
  Hypothesis Hgetter : context_link reader get σ.
  Hypothesis Hsetter : setter_link writer clear σ.
  Local Notation start := ((unlinked,log),σ).
  Local Notation allowed := (history_at σ (bound_log c log)).
  Local Notation getter := (context_client ptr reader get catch_fields).
  Local Notation setter := (clear_client ptr writer clear).
  Local Notation work := (catch_procedure ptr syms bound_code).
  Local Notation program := (unlink_client ptr syms reader get writer clear c).
  Local Notation machine := (sequential_language (job_machine program)).
  Definition unlink_observation :=
    scoped_exit catch_scope catch_public [] report_output (report_slots local_fixed)
      (local_observed erase allowed c).

  Theorem unlink_client_safe :
    adequate (Λ:=machine) NotStuck (job_start program) (start,None) unlink_observation.
  Proof.
    apply (scoped_completion_safe catch_scope catch_public [] report_output
      (report_slots local_fixed) (local_observed erase allowed c) program start
      (local_fixed ++ bound_args c) resources (catch_resources syms) []).
    - apply catch_closed.
    - apply check_roots_exact. by destruct c; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ. iIntros "Hargs Hw".
      have Hresources : ∀ u : catch_memory, allowed u ->
          catch_resources (Σ:=resources) syms γ u ⊣⊢ catch_extra γ (erase u).
      { intros [w τ] [_ [Ht _]]. rewrite /catch_resources /installed /=.
        have Hinstalled : linked syms τ by unfold linked; rewrite Ht.
        by iSplit; [iIntros "[$ _]"|iIntros "$"]. }
      iApply (clear_statement_wp erase allowed (bound_result c) (bound_after c)
        γ η δ local_fixed (catch_resources syms γ)
        (observe_job getter (work (bound_args c))) setter).
      + apply local_instance.
      + exact Hresources.
      + by apply clear_client_wp.
      + iApply (observe_statement_wp γ η δ catch_scope erase allowed catch_heap
          (catch_extra γ) (catch_resources syms γ) catch_fields (Link ContextLink)
          getter local_fixed (bound_args c) start work (catch_effect ptr syms bound_names bound_source)
          (bound_result c) (bound_after c) with "[] Hargs Hw").
        * intros out [w τ] H.
          destruct (proj1 (bound_history ptr syms c log σ Hmethods) _ _ _ H)
            as [-> [-> Hp]]. done.
        * apply local_instance.
        * exact Hresources.
        * apply context_live.
        * by apply context_reader.
        * iApply (checked_generated_wp ptr syms γ η δ bound_identity bound_names bound_source
            bound_code (bound_args c) bound_checked (bound_ready γ c) start Hmethods eq_refl).
  Qed.
End Verification.

(* The second client takes NULL as the new context, even when
   the first client returned NULL. The pending indicator is empty
   throughout both calls. *)
Definition unlink_table :=
  {| st_heap := initial_c.(st_heap);
     st_fntbl := <[192%Z := impl_client_set_context (fn_loc 208%Z)]> context_table.(st_fntbl) |}.

Lemma unlink_ready :
    linked symbols_here unlink_table ∧ context_link 160%Z 176%Z unlink_table ∧
    setter_link 192%Z 208%Z unlink_table.
Proof.
  split.
  - split; [intros []|split]; cbn [unlink_table context_table st_fntbl symbols_here method_address
      invoke_at increment_at echo_at relay_at]; by simplify_map_eq.
  - split; unfold context_link, setter_link;
      cbn [unlink_table context_table st_fntbl initial_c]; by simplify_map_eq.
Qed.

Theorem generated_unlink_verified c :
  let work := unlink_client handles symbols_here 160%Z 176%Z 192%Z 208%Z c in
  let start := (((unlinked,[]),unlink_table),None) in
  (∃ τ, job_finishes work start (local_report c)
    (((unlinked,bound_log c []),τ),None) ∧ preserved unlink_table τ) ∧
  (∀ out τ, job_finishes work start out τ ->
    job_finishes (unlink_local c) (unlinked,None) out (erase τ.1,τ.2) ∧
      history_at unlink_table (bound_log c []) τ.1) ∧
  adequate (Λ:=sequential_language (job_machine work)) NotStuck
    (job_start work) start (unlink_observation c [] unlink_table).
Proof.
  destruct unlink_ready as [Hmethods [Hgetter Hsetter]]. split.
  - apply (unlink_realizes _ _ _ _ _ _ _ _ _ Hmethods Hgetter Hsetter).
    exact (empty_capacity 1 ltac:(by vm_compute)).
  - split.
    + exact (unlink_projects _ _ _ _ _ _ _ _ _ Hmethods Hgetter Hsetter).
    + by apply unlink_client_safe.
Qed.
