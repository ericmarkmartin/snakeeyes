From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ContextManager
  ExceptionStack Tracing.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep HandlerAssets Phases PhaseRuns ManagerStack ManagerSafety
  GetterHeap ManagerHeap ManagerMethod ManagerMethodTyping ManagerMethodSafety
  ManagerOutcome SuppressionGraph SuppressionResult.

Local Notation start := (Installed false).
Local Notation active := (manager_heap Replaced).
Local Notation outer := (2 :: handled_ids outer_scope).
Local Notation machine c := (sequential_language (job_machine (two_activations c))).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat); handlersΣ nat].

Definition twice_post c (r : bool * api_result (completion nat) nat) σ :=
  r = twice_result c ∧ σ = (Replaced,pending r.2) ∧
  heap_closed active ∧ Forall (live active)
    (manager_output r.2 ++ (if r.1 then [] else [2]) ++ outer).

(* One allocation of the object graph and handler state. The two
   reserved manager roots and the caller's reference all point at 2.
   The suppressed branch reuses the world and exact restored scope. *)
Theorem two_activations_safe c :
  adequate (Λ:=machine c) NotStuck (job_start (two_activations c))
    (start,None) (twice_post c).
Proof.
  pose (model := stack_context (manager_program_at c) outer_scope (manager_config c)).
  pose (body := stack_block (manager_program_at c) outer_scope 7).
  have H : adequate (Λ:=machine c) NotStuck (job_start (two_activations c))
      (start,None) (blocks_exit model body body outer_scope manager_heap [2] 2 2 start).
  { apply (graph_two_blocks model body body outer_scope manager_heap [2] 2 2 start
      (with_methods c) (with_methods c) resources (λ γ u, manager_extra γ u None) []).
    - apply manager_closed.
    - by apply check_roots_exact; vm_compute.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ η δ. iSplit; iApply manager_method_link. }
  destruct H as [Hdone Hsteps]. constructor; last done.
  intros rest [u err] r Hrun.
  destruct (Hdone rest _ _ Hrun) as (Herr & Hboth & Hclosed & Hlive).
  apply (twice_effect c) in Hboth as [-> Hu].
  cbn [fst snd] in Herr,Hu. subst u err. done.
Qed.

Theorem two_activations_verified c :
  job_finishes (two_activations c) (start,None) (twice_result c)
    (Replaced,pending (twice_result c).2) ∧
  adequate (Λ:=machine c) NotStuck (job_start (two_activations c))
    (start,None) (twice_post c).
Proof. split; [by apply twice_exact|apply two_activations_safe]. Qed.
