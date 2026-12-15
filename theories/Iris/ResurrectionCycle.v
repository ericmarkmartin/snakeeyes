From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Finalizers.
Require SnakeEyes.Runtime.GC.
From SnakeEyes.Iris Require Import Ownership Allocation Collection GraphBootstrap
  Finalizers Resurrection.

(* The class, object 0, also represents a saved error. Objects 1 and 2
   refer to one another. Only 1 has a finalizer. *)
Definition original := FinalizerWorld Cycle.heap {[+ 0 +]} ∅.
Definition registered := register original 1.
Definition kept := start registered 1.
Definition dropped := finish (retire kept) 1.

Lemma cycle_valid : heap_closed Cycle.heap.
Proof.
  have Hclass : is_class Cycle.heap 0 by exists Cycle.cls, [].
  have Hnode : record_valid Cycle.heap Cycle.node by apply initial_record_valid.
  intros x d Hx.
  have Hrecords : d = Cycle.cls \/ d = Cycle.points_to 1 \/ d = Cycle.points_to 2.
  { rewrite /object_at /Cycle.heap !lookup_insert_Some lookup_empty in Hx. naive_solver. }
  destruct Hrecords as [->|[->| ->]].
  - apply initial_record_valid; first done. intros y. by rewrite elem_of_nil.
  - apply put_attribute_valid; last done. by exists (Cycle.points_to 2).
  - apply put_attribute_valid; last done. by exists (Cycle.points_to 1).
Qed.

Lemma no_finalizer_pending :
  ready kept /\ ready dropped.
Proof.
  suffices H : forall x, ~armed kept x.
  { split; intros x Hx; exfalso; exact (H x Hx). }
  intros x. rewrite /armed /kept /start /registered /register /original /= insert_insert_eq.
  rewrite lookup_insert_Some lookup_empty. naive_solver.
Qed.

Lemma kept_cycle :
  size (reclaimed kept) = 0 /\
  graph (retire kept) !! 1 = Some (Some (Cycle.points_to 2)) /\
  graph (retire kept) !! 2 = Some (Some (Cycle.points_to 1)) /\
  GC.inspect GC.IsFinalized true (gc_header (retire kept) 1) = true.
Proof. vm_compute. by repeat split. Qed.

Lemma dropped_cycle :
  size (reclaimed dropped) = 2 /\
  reclaimed dropped !! 1 = Some (Cycle.points_to 2) /\
  reclaimed dropped !! 2 = Some (Cycle.points_to 1).
Proof. vm_compute. by repeat split. Qed.

(* The first pass reports the exception raised by 1, restores error 0
   and collects nothing. After the retained reference is dropped, the
   next pass retires both objects without repeating the finalizer. *)
Example resurrection_cycle `{!objectsG Σ nat, !ghost_mapG Σ nat bool, !ghost_varG Σ (option nat)} :
  ⊢ |==> ∃ γ κ δ,
    finalizer_store γ κ (retire dropped) ∗ finalized κ 1 ∗
    retired γ 1 ∗ retired γ 2 ∗ indicator δ (Some 0) ∗ root γ 0 ∗
    ⌜GC.collect (traced_cycle raising) (GC.GCState true false registered) 0%Z
       (GC.GCState true false (retire kept)) /\
     GC.collect (traced_cycle raising) (GC.GCState true false dropped) 2%Z
       (GC.GCState true false (retire dropped)) /\ ~armed dropped 1⌝.
Proof.
  iMod (bootstrap_graph Cycle.heap {[+ 0 +]} cycle_valid) as (γ) "(Hs & _ & Herror)".
  { intros x. rewrite gmultiset_elem_of_singleton. intros ->. by exists Cycle.cls. }
  iEval (rewrite big_sepMS_singleton) in "Herror".
  iMod (allocate_registry with "Hs") as (κ) "Hs".
  iMod (arm_finalizer γ κ original 1 with "Hs") as "Hs"; [done|by exists (Cycle.points_to 2)|].
  iMod (ghost_var_alloc (Some 0)) as (δ) "Hslot".
  iMod (resurrect_once γ κ δ registered 1 (Some 0) with "Hs Hslot Herror")
    as "(Hretained & Hs & #Hmark & Hslot & Herror & %Hstep)"; first done.
  have Hpass : pass raising [1] registered kept by eapply PassStep; [exact Hstep|constructor].
  iMod (complete_pass raising γ κ registered kept [1] Hpass (proj1 no_finalizer_pending)
    with "Hs") as "(Hs & _ & %Hfirst)".
  iMod (end_callback γ κ (retire kept) 1 with "Hs Hretained") as "Hs".
  iDestruct (no_repeat γ κ dropped 1 with "Hs Hmark") as %Honce.
  iMod (complete_pass raising γ κ dropped dropped [] (PassDone _ _) (proj2 no_finalizer_pending)
    with "Hs") as "(Hs & #Hdead & %Hsecond)".
  destruct dropped_cycle as (Hcount & Hleft & Hright).
  iDestruct (retired_member _ _ _ _ Hleft with "Hdead") as "#Hone".
  iDestruct (retired_member _ _ _ _ Hright with "Hdead") as "#Htwo".
  rewrite (proj1 kept_cycle) in Hfirst. rewrite Hcount in Hsecond.
  iModIntro. iExists γ, κ, δ. iFrame "Hmark Hone Htwo". iFrame.
  iPureIntro. exact (conj (proj2 Hfirst) (conj (proj2 Hsecond) Honce)).
Qed.
