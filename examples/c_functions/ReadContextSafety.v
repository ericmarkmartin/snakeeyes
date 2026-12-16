From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionFields ExceptionStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseWP PhaseRuns HandlerAssets
  Segment FrameControl ScopedCompletion StatementSlots StatementLink WithTailRuns
  CatchStack CatchHeap CatchHeapWP CatchProgram CaptureStatement CatchReport.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  MixedPrograms NestedSafety CatchBindings CatchContract CatchRetains
  ContextBinding ContextCapture.

Local Open Scope nat_scope.
Local Notation fixed := (fixed_slots catch_identity catch_table).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state catch_memory nat); handlersΣ nat].

Section Verification.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable client api : addr.
  Variable c : catch_case.
  Variable log : list nat.
  Variable σ : state.
  Hypothesis Hmethods : linked syms σ.
  Hypothesis Hgetter : context_link client api σ.
  Local Notation start := ((unlinked,log),σ).
  Local Notation allowed := (history_at σ (catch_log c log)).
  Local Notation work := (capture_client ptr syms client api c).
  Local Notation machine := (sequential_language (job_machine work)).
  Definition context_observation :=
    scoped_exit catch_scope catch_public [] report_output (report_slots fixed)
      (report_observation erase allowed c).

  Theorem capture_safe :
    adequate (Λ:=machine) NotStuck (job_start work) (start,None) context_observation.
  Proof.
    apply (scoped_completion_safe catch_scope catch_public [] report_output (report_slots fixed)
      (report_observation erase allowed c) work start (fixed ++ catch_args c)
      resources (catch_resources syms) []).
    - apply catch_closed.
    - apply check_roots_exact. by destruct c; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ.
      iApply (observe_statement_wp γ η δ catch_scope erase allowed catch_heap
        (catch_extra γ) (catch_resources syms γ) catch_fields (Link ContextLink)
        (context_client ptr client api catch_fields) fixed (catch_args c) start
        (catch_generated ptr syms) (catch_concrete ptr syms)
        (catch_result c) (catch_after c) with "[]").
      + intros out [w τ] H.
        destruct (proj1 (catch_history ptr syms c log σ Hmethods) _ _ _ H)
          as [-> [-> Hp]]. done.
      + apply pending_instance.
      + intros [w τ] [_ [Ht _]]. rewrite /catch_resources /installed /=.
        have Hinstalled : linked syms τ by unfold linked; rewrite Ht.
        by iSplit; [iIntros "[$ _]"|iIntros "$"].
      + apply context_live.
      + by apply context_reader.
      + iApply (catch_generated_wp ptr syms γ η δ c start Hmethods eq_refl).
  Qed.
End Verification.

(* One native table dispatches both generated clients. Their imports
   are the Echo retain operation and the stored-context getter. The
   only operation on the pending indicator here is abstract take. *)
Definition context_table :=
  {| st_heap := initial_c.(st_heap);
     st_fntbl := <[160%Z := impl_client_context (fn_loc 176%Z)]> initial_c.(st_fntbl) |}.

Lemma table_ready :
    linked symbols_here context_table ∧ context_link 160%Z 176%Z context_table.
Proof.
  split.
  - split; [intros []|split]; cbn [context_table st_fntbl symbols_here method_address
      invoke_at increment_at echo_at relay_at]; by simplify_map_eq.
  - by unfold context_link; cbn [context_table st_fntbl initial_c]; simplify_map_eq.
Qed.

Theorem generated_report_verified c :
  let work := capture_client handles symbols_here 160%Z 176%Z c in
  let start := (((unlinked,[]),context_table),None) in
  (∃ τ, job_finishes work start (catch_report c)
    (((catch_after c,catch_log c []),τ),None) ∧ preserved context_table τ) ∧
  (∀ out τ, job_finishes work start out τ ->
    job_finishes (reporting c) (unlinked,None) out (erase τ.1,τ.2) ∧
      history_at context_table (catch_log c []) τ.1) ∧
  adequate (Λ:=sequential_language (job_machine work)) NotStuck
    (job_start work) start (context_observation c [] context_table).
Proof.
  destruct table_ready as [Hmethods Hgetter]. split.
  - apply (capture_realizes _ _ _ _ _ _ _ Hmethods Hgetter).
    exact (empty_capacity 1 ltac:(by vm_compute)).
  - split.
    + exact (capture_projects _ _ _ _ _ _ _ Hmethods Hgetter).
    + by apply capture_safe.
Qed.
