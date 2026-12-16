From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager NativeStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  StackProgram Segment FrameControl InlineExpression ScopedCompletion GetterHeap ManagerHeap
  ManagerMethod ManagerMethodTyping StatementSlots Statements StatementCheck StatementRuns
  StatementGraph StatementLink WithTailRuns ShadowProgram ShadowResult ShadowLink.

Local Open Scope nat_scope.
Local Notation machine f := (sequential_language (job_machine (shadow_job f))).
Local Notation start f := (job_start (shadow_job f)).
Local Notation fixed := (fixed_slots 22 shadow_table).
Local Notation active := (manager_heap Replaced).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat); handlersΣ nat].

Theorem shadow_finishes fails abort out σ :
  job_finishes (shadow_job fails) (Installed abort,None) out σ <->
    out = shadow_result fails abort ∧ σ = (Replaced,local_pending out).
Proof.
  have H := stack_statement_exact (shadow_stack fails) outer_scope (shadow_config fails)
    shadow_dispatch (shadow_api fails) (frame_participant (shadow_api fails) manager_bodies)
    (single_segment (shadow_api fails) manager_bodies) (callbacks (reject_call (scoped_error outer_scope)))
    shadow_table shadow_names shadow_source shadow_code shadow_args (Installed abort)
    (frame_returns _ _) eq_refl checked_shadow.
  rewrite H. split.
  - intros (u & Hact & ->). by apply (shadow_exact fails abort) in Hact as [-> ->].
  - intros [-> ->]. exists Replaced. split; last done. by apply (shadow_exact fails abort).
Qed.

Definition shadow_observation fails abort out σ :=
  out = shadow_result fails abort ∧ σ = (Replaced,local_pending out) ∧ heap_closed active ∧
  Forall (live active)
    (completion_output (local_observation out) ++ (fixed ++ out.1) ++ handled_ids outer_scope).

(* Both the caller-visible answer and all surviving local slots are
   live. Resuming with a stale binding would violate this postcondition
   even if that old identity were still present in the heap. *)
Theorem shadow_safe fails abort :
  adequate (Λ:=machine fails) NotStuck (start fails) (Installed abort,None)
    (shadow_observation fails abort).
Proof.
  have H : adequate (Λ:=machine fails) NotStuck (start fails) (Installed abort,None)
      (scoped_exit outer_scope manager_heap [] local_observation (λ r, fixed ++ r.1)
        (shadow_action fails (Installed abort))).
  { apply (statement_graph_safe outer_scope manager_heap [] fixed shadow_args
      (evaluate_statement (shadow_effective fails outer_scope) (shadow_model fails)
        shadow_table shadow_names shadow_source) (shadow_job fails) (Installed abort) resources
      (λ γ u, manager_extra γ u None) []).
    - apply manager_closed.
    - apply check_roots_exact. by destruct abort; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ. apply shadow_link. }
  destruct H as [Hdone Hsteps]. constructor; last done.
  intros rest [u err] r Hrun.
  destruct (Hdone rest _ _ Hrun) as (Herr & Hact & Hclosed & Hlive).
  apply (shadow_exact fails abort) in Hact as [-> Hu]. cbn [fst snd] in Herr,Hu.
  subst u err. by destruct abort.
Qed.

Theorem shadow_verified fails abort :
  job_finishes (shadow_job fails) (Installed abort,None) (shadow_result fails abort)
    (Replaced,local_pending (shadow_result fails abort)) ∧
  adequate (Λ:=machine fails) NotStuck (start fails) (Installed abort,None)
    (shadow_observation fails abort).
Proof. split; [by apply shadow_finishes|apply shadow_safe]. Qed.
