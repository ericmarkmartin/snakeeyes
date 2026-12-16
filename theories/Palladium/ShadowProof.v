From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager NativeStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  StackProgram Segment FrameControl InlineExpression ScopedCompletion GetterHeap ManagerHeap
  ManagerMethod ManagerMethodTyping StatementSlots Statements StatementCheck StatementRuns
  StatementGraph StatementLink StatementTrace StatementConclusion WithTailRuns ShadowProgram ShadowResult ShadowLink.

Local Open Scope nat_scope.
Local Notation machine f := (sequential_language (job_machine (shadow_job f))).
Local Notation start f := (job_start (shadow_job f)).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat); handlersΣ nat].


Section Profile.
  Variable fails : bool.
  Variable names : list string.
  Variable source : Stmt.statement string.
  Variable code : Stmt.code.
  Variable xs : list nat.
  Variable w : access_state.
  Variable out : local_result nat nat nat.
  Local Notation run := (statement_stack (shadow_stack fails) outer_scope
    (shadow_config fails) id shadow_table code xs).
  Local Notation meaning := (evaluate_statement (shadow_effective fails) (shadow_models fails)
    shadow_table outer_scope names source).
  Hypothesis checked : check_parameters shadow_table names (length xs) source = Some code.
  Hypothesis exact_run : transition_at (meaning xs) w out Replaced.

  Theorem shadow_run :
    ∀ r σ, job_finishes run (w,None) r σ <-> r = out ∧ σ = (Replaced,local_pending r).
  Proof.
    apply (statement_conclusion _ _ _ _ _ exact_run).
    apply (stack_statement_exact (shadow_stack fails) outer_scope (shadow_config fails)
      shadow_dispatch (shadow_api fails) (frame_participant (shadow_api fails) manager_bodies)
      (single_segment (shadow_api fails) manager_bodies) (λ t, callbacks (reject_call (scoped_error t)))
      shadow_table names source code xs w (frame_returns _ _) (λ _, eq_refl) checked).
  Qed.

  Variable identity : nat.
  Local Notation owned := (fixed_slots identity shadow_table).

  Theorem shadow_safety :
    statement_sites code = [] ->
    Forall (live (manager_heap w)) ((owned ++ xs) ++ handled_ids outer_scope) ->
    adequate (Λ:=sequential_language (job_machine run)) NotStuck (job_start run) (w,None)
      (statement_observation outer_scope manager_heap [] owned out Replaced).
  Proof.
    intros Hsites Hlive. apply (statement_safe_result _ _ _ _ _ _ _ _ _ exact_run).
    apply (statement_graph_safe outer_scope manager_heap [] owned xs meaning run w resources
      (λ γ u, manager_extra γ u None) []).
    - apply manager_closed.
    - done.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ.
      apply (link_shadow_statement fails γ η δ identity names source code xs w checked Hsites).
  Qed.
End Profile.

Theorem shadow_finishes fails abort out σ :
  job_finishes (shadow_job fails) (Installed abort,None) out σ <->
    out = shadow_result fails abort ∧ σ = (Replaced,local_pending out).
Proof.
  apply (shadow_run fails shadow_names shadow_source shadow_code shadow_args (Installed abort)
    (shadow_result fails abort) checked_shadow (shadow_exact fails abort)).
Qed.

Definition shadow_observation fails abort :=
  statement_observation outer_scope manager_heap [] (fixed_slots 22 shadow_table)
    (shadow_result fails abort) Replaced.

(* Both the caller-visible answer and all surviving local slots are
   live. Resuming with a stale binding would violate this postcondition
   even if that old identity were still present in the heap. *)
Theorem shadow_safe fails abort :
  adequate (Λ:=machine fails) NotStuck (start fails) (Installed abort,None)
    (shadow_observation fails abort).
Proof.
  apply (shadow_safety fails shadow_names shadow_source shadow_code shadow_args (Installed abort)
    (shadow_result fails abort) checked_shadow (shadow_exact fails abort) 22 shadow_sites).
  apply check_roots_exact. by destruct abort; vm_compute.
Qed.

Theorem shadow_verified fails abort :
  job_finishes (shadow_job fails) (Installed abort,None) (shadow_result fails abort)
    (Replaced,local_pending (shadow_result fails abort)) ∧
  adequate (Λ:=machine fails) NotStuck (start fails) (Installed abort,None)
    (shadow_observation fails abort).
Proof. split; [by apply shadow_finishes|apply shadow_safe]. Qed.
