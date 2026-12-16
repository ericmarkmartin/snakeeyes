From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Interop
  ContextManager Tracing Collection.
From SnakeEyes.Palladium Require Import Lockstep Phases PhaseRuns HandlerAssets ManagerSafety
  ManagerStackRuns SavedGlobalModel GetterHeap ManagerHeap ManagerMethod ManagerMethodSafety
  ManagerOutcome.

Local Notation active := (manager_heap Replaced).

(* The new class no longer leads to the saved exit, nor does any
   other object. The manager machine retains the callable itself. *)
Lemma old_exit_unlinked x d : object_at active x d -> ¬strong_edge d 5.
Proof.
  rewrite -children_exact. intros Hx.
  rewrite /object_at /manager_heap /manager_base in Hx.
  repeat (rewrite lookup_insert_Some in Hx; destruct Hx as [[_ [= <-]]|[_ Hx]]).
  all: try (apply lookup_gset_to_gmap_Some in Hx as [_ [= <-]]).
  all: rewrite -bool_decide_eq_false; vm_compute; reflexivity.
Qed.

Theorem old_exit_sweep rs : rooted active rs -> (live (sweep active rs) 5 <-> 5 ∈ rs).
Proof.
  intros Hr. rewrite sweep_live //; last apply manager_closed.
  split; last by constructor. intros H. inversion H; subst; first done.
  exfalso. by eapply old_exit_unlinked.
Qed.

Definition manager_observation c w out σ :=
  out = manager_outcome c w ∧ σ = (Replaced,pending out) ∧ heap_closed active ∧
  Forall (live active) (manager_output out ++ 2 :: handled_ids outer_scope).

Theorem with_methods_exact c w out σ :
  job_finishes (with_methods c 2) (w,None) out σ <->
    out = manager_outcome c w ∧ σ = (Replaced,pending out).
Proof.
  rewrite (stack_manager_exact (manager_program_at c) outer_scope (manager_config c)
    7 2 w out σ).
  split.
  - intros (u & Hctx & ->). by apply (method_effect c w) in Hctx as [-> ->].
  - intros [-> ->]. exists Replaced. split; last done. by apply (method_effect c w).
Qed.

Theorem verified_manager c w :
  job_finishes (with_methods c 2) (w,None) (manager_outcome c w)
    (Replaced,pending (manager_outcome c w)) ∧
  adequate (Λ:=sequential_language (job_machine (with_methods c 2))) NotStuck
    (job_start (with_methods c 2)) (w,None) (manager_observation c w).
Proof.
  split; first by apply with_methods_exact.
  have Hlive : live (manager_heap w) 2 by exists global_receiver.
  destruct (with_methods_safe c 2 w Hlive) as [Hdone Hsafe].
  constructor; last done. intros rest [u err] r Hrun.
  destruct (Hdone rest _ _ Hrun) as (Herr & Hctx & Hclosed & Hroots).
  apply (method_effect c w) in Hctx as [-> Hu].
  cbn [fst snd] in Herr,Hu. subst u err. done.
Qed.
