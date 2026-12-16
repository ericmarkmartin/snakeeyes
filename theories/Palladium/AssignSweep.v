From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing CheckGraph Result.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap.
From SnakeEyes.Palladium Require Import ExpressionTransition ExpressionGraph
  StatementLink CatchHeap CatchProgram AssignProgram.

Local Open Scope nat_scope.

(* Observation at suite exit, before the caller drops the local
   vector. An exceptional exit counts the pending root, just as
   an ordinary return counts the independent result root. *)
Definition write_retained c :=
  exit_identity (write_reply c) :: fixed_slots write_identity catch_table ++ written c.
Definition write_owners c : gmultiset nat := list_to_set_disj (write_retained c).
Definition write_heap c := catch_heap (write_after c).
Definition write_swept c := sweep (write_heap c) (write_owners c).
Definition keep_initial c := bool_decide (initial_current c = transformed c).

Lemma write_owners_live c :
  Forall (live (write_heap c)) (write_retained c).
Proof. apply check_roots_exact. by destruct c as [[] [] []]; vm_compute. Qed.

Lemma write_roots c : rooted (write_heap c) (write_owners c).
Proof.
  intros x Hx. apply (proj1 (Forall_forall _ _) (write_owners_live c)).
  by apply elem_of_list_to_set_disj.
Qed.

Lemma keep_initial_cases c :
  keep_initial c = true <-> initially_same c = true ∨ failure_at c = InTransform.
Proof. destruct c as [[] [] []]; cbn; naive_solver. Qed.

Lemma write_return_count c x :
  write_reply c = Returned x -> multiplicity x (write_owners c) = 2.
Proof. destruct c as [[] [] []]; try discriminate; intros [= <-]; done. Qed.

Lemma initial_mark c :
  initial_current c ∈ mark (write_heap c) (write_owners c) <-> keep_initial c = true.
Proof.
  rewrite -(bool_decide_eq_true (initial_current c ∈ mark (write_heap c) (write_owners c))).
  by destruct c as [[] [] []]; vm_compute; naive_solver.
Qed.

(* Any additional caller roots can only increase the multiplicity.
   This consequence does not assume a closed list of all owners. *)
Lemma write_returns_two `{!objectsG Σ nat} γ c x h roots :
  write_reply c = Returned x ->
  object_store γ h roots -∗ list_roots γ (write_retained c) -∗
  ⌜2 ≤ multiplicity x roots⌝.
Proof.
  iIntros (Hr) "Hs Hrefs".
  iDestruct (list_roots_included with "Hs Hrefs") as %Hsub.
  iPureIntro. rewrite -(write_return_count c x Hr).
  exact (Hsub x).
Qed.

(* Reclamation requires the full root multiset.
   If the RHS failed or returned the same object, 13 or 6 survives
   in the slot. Otherwise the old object 6 can be retired. *)
Definition old_slot_status `{!objectsG Σ nat} γ c : iProp Σ :=
  if keep_initial c then ⌜live (write_swept c) (initial_current c)⌝%I
  else retired γ (initial_current c).

Lemma write_exit_sweep `{!objectsG Σ nat} γ c :
  tracing_state γ (write_heap c) (write_owners c) ==∗
  tracing_state γ (write_swept c) (write_owners c) ∗ old_slot_status γ c.
Proof.
  iIntros "Hs". iMod (trace_sweep with "Hs") as "(Hs & Hdead & _)".
  iModIntro. iFrame "Hs". rewrite /old_slot_status. destruct (keep_initial c) eqn:Hkeep.
  - iPureIntro. apply (proj2 (sweep_live _ _ _ (catch_closed (write_after c)) (write_roots c))).
    exact (proj1 (mark_exact _ _ (catch_closed (write_after c)) (write_roots c) _)
      (proj2 (initial_mark c) Hkeep)).
  - have Hx : live (write_heap c) (initial_current c).
    { destruct c as [stage caught []].
      - by exists (linked_record 31 false).
      - by eexists. }
    destruct Hx as [d Hd].
    iApply (retired_member γ (candidates (write_heap c) (write_owners c))
      (initial_current c) d with "Hdead").
    by rewrite candidate_lookup initial_mark Hkeep.
Qed.

Theorem write_lifetime `{!objectsG Σ nat} c :
  ⊢ |==> ∃ γ, tracing_state γ (write_swept c) (write_owners c) ∗
      list_roots γ (write_retained c) ∗ old_slot_status γ c.
Proof.
  iMod (bootstrap_graph (Σ:=Σ) _ (write_owners c) (catch_closed (write_after c)) (write_roots c))
    as (γ) "(Hs & _ & Hrefs)".
  iMod (write_exit_sweep γ c with "Hs") as "[Hs Hold]".
  iModIntro. iExists γ. iFrame.
  by iEval (rewrite /write_owners roots_from_multiset) in "Hrefs".
Qed.
