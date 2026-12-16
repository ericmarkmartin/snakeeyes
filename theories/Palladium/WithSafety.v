From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace ExceptionStack
  ContextManager NativeStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns HandlerAssets
  StackProgram Segment FrameControl InlineExpression ScopedCompletion GetterHeap ManagerHeap ManagerMethod ManagerMethodTyping ManagerTrace
  ManagerMethodEffects ManagerOutcome
  WithSource WithCheck WithProgram WithTransfer WithExamples WithEffects WithClient.

Local Notation program c h := (timed_program c h).
Local Notation machine c h := (sequential_language (job_machine (program c h))).
Local Notation start c h := (job_start (program c h)).
Local Notation active := (manager_heap Replaced).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat); handlersΣ nat].

Definition timed_observation c h w out σ :=
  out = timed_outcome c h w ∧ σ = (Replaced,pending out) ∧ heap_closed active ∧
  Forall (live active) (completion_output out ++ timed_roots h ++ handled_ids outer_scope).

(* The call argument x and local shadowing it may be the same
   object. Their holds are separate from a successful return value
   and from the enclosing handled exception slots. *)
Theorem timed_safe c h w :
  adequate (Λ:=machine c h) NotStuck (start c h) (w,None) (timed_observation c h w).
Proof.
  have H : adequate (Λ:=machine c h) NotStuck (start c h) (w,None)
      (scoped_exit outer_scope manager_heap [] id (λ _, timed_roots h) (timed_action c h w)).
  { apply (scoped_completion_safe outer_scope manager_heap [] id (λ _,timed_roots h)
      (timed_action c h w) (program c h) w (timed_roots h) resources
      (λ γ u, manager_extra γ u None) []).
    - apply manager_closed.
    - apply check_roots_exact. by destruct h,w; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ. apply typed_timed_program. }
  destruct H as [Hdone Hsteps]. constructor; last done.
  intros rest [u err] r Hrun.
  destruct (Hdone rest _ _ Hrun) as (Herr & Hact & Hclosed & Hlive).
  apply (timed_answer c h w) in Hact as [-> Hu]. cbn [fst snd id] in Herr,Hu.
  subst u err. done.
Qed.

Theorem timed_exact c h w out σ :
  job_finishes (program c h) (w,None) out σ <->
    out = timed_outcome c h w ∧ σ = (Replaced,pending out).
Proof.
  have H := with_program_exact (manager_program_at c) outer_scope (manager_config c)
    (manager_dispatch c) manager_api (frame_participant manager_api manager_bodies)
    (single_segment manager_api manager_bodies) (callbacks (reject_call (scoped_error outer_scope)))
    (timed_source h) timed_inputs (timed_code h) w (frame_returns _ _) eq_refl
    (proj1 (proj1 (object_with_iff (timed_source h) timed_inputs (timed_code h)) (checked_header h))).
  rewrite H. split.
  - intros (u & Hact & ->). by apply (timed_answer c h w) in Hact as [-> ->].
  - intros [-> ->]. exists Replaced. split; last done. by apply (timed_answer c h w).
Qed.

Theorem timed_verified c h w :
  job_finishes (program c h) (w,None) (timed_outcome c h w)
    (Replaced,pending (timed_outcome c h w)) ∧
  adequate (Λ:=machine c h) NotStuck (start c h) (w,None) (timed_observation c h w).
Proof. split; [by apply timed_exact|apply timed_safe]. Qed.

(* Exact stage results identify the two roots released by
   [closing_balance]. The separately held input x survives. *)
Example return_abandoned :
  let api := managed_api BodyReturns outer_scope in
  let model := timed_model BodyReturns in
  let stmt := timed_source FieldHeader in
  job_finishes (program BodyReturns FieldHeader) (Installed false,None) (Raised 13)
    (Replaced,Some 13) ∧
  effect_at (acquire_expression api stmt timed_inputs) (Installed false) (Returned 2) Replaced ∧
  effect_at (enter_context model 2) Replaced (Returned (14,2)) Replaced ∧
  effect_at (suite_expression api stmt timed_inputs 2) Replaced (Returned 2) Replaced ∧
  effect_at (leave_context model 14 (Returned 2)) Replaced (Raised 13) Replaced ∧
  closing_slots 2 (Returned 2) (Raised 13) = [2;2].
Proof.
  intros api model stmt. split; first by apply timed_exact.
  split.
  { intros out u. rewrite /stmt /timed_inputs field_header. apply (entry_effect (Installed false)). }
  split.
  { exact (enter_success_at model 2 3 14 Replaced Replaced 2 Replaced
      (bind_both BodyReturns Replaced) (entry_call BodyReturns Replaced)). }
  split.
  { intros out u. rewrite /stmt /timed_inputs shadowed_suite. apply (block_call BodyReturns Replaced). }
  split; last done. intros out u.
  by rewrite (leaving_at model _ 14 _ _ _ (changed_exit_call BodyReturns (Returned 2) Replaced)).
Qed.
