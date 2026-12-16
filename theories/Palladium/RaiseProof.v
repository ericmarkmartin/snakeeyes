From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager NativeStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets SavedGlobalModel
  StackProgram Segment FrameControl InlineExpression ScopedCompletion GetterHeap ManagerHeap
  ManagerMethod ManagerMethodTyping StatementSlots Statements StatementCheck StatementRuns
  StatementGraph StatementLink StatementTrace StatementConclusion StatementRaise StatementRaiseWP
  WithTailRuns ShadowProgram ShadowLink ShadowProof RescueProgram RaiseProgram RaiseResult.

Local Open Scope nat_scope.
Local Notation program f r := (reraise_job f r).
Local Notation machine j := (sequential_language (job_machine j)).
Local Notation observed identity s :=
  (statement_observation s manager_heap [] (fixed_slots identity shadow_table)).

Theorem reraise_verified fails reject w :
  job_finishes (program fails reject) (w,None) (reraise_result fails reject w)
    (Replaced,local_pending (reraise_result fails reject w)) ∧
  adequate (Λ:=machine (program fails reject)) NotStuck
    (job_start (program fails reject)) (w,None)
    (observed reraise_identity outer_scope (reraise_result fails reject w) Replaced).
Proof.
  split.
  - by apply (shadow_run fails rescue_names reraise_source reraise_code (rescue_args reject)
      w (reraise_result fails reject w) checked_reraise (reraise_exact fails reject w)).
  - apply (shadow_safety fails rescue_names reraise_source reraise_code (rescue_args reject)
      w (reraise_result fails reject w) checked_reraise (reraise_exact fails reject w)
      reraise_identity reraise_sites).
    apply check_roots_exact. by destruct w,reject; vm_compute.
Qed.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat); handlersΣ nat].

Section Fallback.
  Variable empty : bool.
  Local Notation s := (bare_scope empty).
  Local Notation args := (bare_args empty).
  Local Notation owned := (fixed_slots (bare_identity empty) shadow_table).
  Local Notation run := (bare_job empty).
  Local Notation action := (evaluate_statement_with (shadow_effective false) (shadow_models false)
    shadow_table bare_service s bare_names (bare_source empty)).

  Lemma checked_inputs :
    check_parameters shadow_table bare_names (length args) (bare_source empty) =
      Some (bare_code empty).
  Proof. apply checked_bare. Qed.

  Lemma bare_finishes r σ :
    job_finishes run (Replaced,None) r σ <->
      r = bare_result empty ∧ σ = (Replaced,local_pending r).
  Proof.
    apply (statement_conclusion _ _ _ _ _ (bare_exact empty)).
    apply (stack_statement_exact_with (shadow_stack false) s (shadow_config false)
      shadow_dispatch (shadow_api false) (frame_participant (shadow_api false) manager_bodies)
      (single_segment (shadow_api false) manager_bodies) (λ t, callbacks (reject_call (scoped_error t)))
      shadow_table bare_service bare_names (bare_source empty) (bare_code empty) args Replaced
      (frame_returns _ _) (λ _, eq_refl) checked_inputs).
  Qed.

  (* The preset RuntimeError object is 16. In the inherited case
     the service is available but must not be used. The answer after
     cleanup is 17 from the enclosing handler. *)
  Theorem bare_verified :
    job_finishes run (Replaced,None) (bare_result empty) (Replaced,Some (bare_error empty)) ∧
    adequate (Λ:=machine run) NotStuck (job_start run) (Replaced,None)
      (observed (bare_identity empty) s (bare_result empty) Replaced).
  Proof.
    split; first by apply bare_finishes.
    apply (statement_safe_result _ _ _ _ _ _ _ _ _ (bare_exact empty)).
    apply (statement_graph_safe s manager_heap [] owned args action run Replaced resources
      (λ γ u, manager_extra γ u None) []).
    - apply manager_closed.
    - apply check_roots_exact. by destruct empty; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ.
      iApply (link_shadow_statement_with false γ η δ s bare_service (bare_identity empty)
        bare_names (bare_source empty) (bare_code empty) args Replaced checked_inputs with "[]").
      + apply (services_under _ _ _ _ _ _ bare_service _ _ _ _ _ _ true).
        * intros _ u. apply reserved_ready.
        * by destruct (proj1 (parameters_valid _ _ _ _ _) checked_inputs) as [_ [_ H]].
        * exact (proj2 (bare_requests empty)).
      + iApply (reserved_control _ _ _ 16). intros w. by exists (global_plain []).
  Qed.
End Fallback.
