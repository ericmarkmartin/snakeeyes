From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing CheckGraph Result
  Errors ExceptionFields.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing TracingUpdates
  MethodGraph GraphBootstrap.
From SnakeEyes.Palladium Require Import ExpressionGraph CatchHeap CatchHeapWP CatchProgram CatchLocal
  CaptureStatement CatchReport ClearContext BoundReport.

Local Open Scope nat_scope.

(* Take the exact multiset of roots immediately after the caller
   takes a replacement exception. Original exception 13 has no
   ordinary local. At this point it is reachable through 17. *)
Definition owner_slots c := 17 :: local_fixed ++ bound_args c.
Definition owners c : gmultiset nat := list_to_set_disj (owner_slots c).
Definition saved_roots c := owners c ⊎ {[+ 13 +]}.
Definition detached_heap := catch_heap unlinked.
Definition with_saved c := sweep detached_heap (saved_roots c).
Definition after_drop c := sweep (with_saved c) (owners c).

Lemma original_not_saved c : 13 ∉ owners c.
Proof.
  rewrite /owners elem_of_list_to_set_disj /owner_slots elem_of_cons elem_of_app.
  have Hf : 13 ∉ local_fixed by apply (proj1 (bool_decide_eq_true _)).
  have Hx := no_input_exception c. naive_solver.
Qed.

Lemma replacement_graph c :
  bound_answer c = Raised 17 ->
  local_packet c = (Some 17,Some 13) ∧
  bound_after c = mark_context FailedGuard unlinked ∧
  context_of (bound_after c) 17 = Some 13 ∧
  local_fixed ++ bound_args c ++ [13] = report_slots local_fixed (local_report c).
Proof. by destruct c; try discriminate. Qed.

Lemma before_reaches c :
  bound_answer c = Raised 17 -> reaches (catch_heap (bound_after c)) (owners c) 13.
Proof.
  intros H. destruct (replacement_graph _ H) as (_ & -> & _).
  eapply (ReachEdge _ _ 17 (linked_record 39 true)).
  - apply ReachRoot. rewrite /owners elem_of_list_to_set_disj. by left.
  - done.
  - right. left. by exists context_key.
Qed.

Lemma no_original_edges x d :
  object_at detached_heap x d -> ¬ strong_edge d 13.
Proof.
  intros Hx. have Hcheck : forallb
      (λ entry, negb (bool_decide (13 ∈ children entry.2)))
      (map_to_list (records detached_heap)) = true by vm_compute.
  apply forallb_forall with (x:=(x,d)) in Hcheck.
  - by rewrite Bool.negb_true_iff bool_decide_eq_false children_exact in Hcheck.
  - apply list_elem_of_In, elem_of_map_to_list. by rewrite /records lookup_omap Hx.
Qed.

Lemma no_original_path c :
  ¬ reaches (with_saved c) (owners c) 13.
Proof.
  intros H. inversion H as [v Hv|x d y Hreach Hx Hedge]; subst.
  - by apply (original_not_saved c).
  - exact (no_original_edges x d (proj1 (proj1
      (sweep_record detached_heap (saved_roots c) x d) Hx)) Hedge).
Qed.

Section Sweep.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable c : bound_case.

  Lemma read_clear_sweep :
    bound_answer c = Raised 17 ->
    tracing_state γ (catch_heap (bound_after c)) (owners c) ==∗
    tracing_state γ (with_saved c) (saved_roots c) ∗ root γ 13 ∗
       ⌜live (with_saved c) 13⌝.
  Proof.
    iIntros (Hrep) "Hs".
    destruct (replacement_graph _ Hrep) as (_ & _ & Hcontext & _).
    have Hlive := context_live (bound_after c) 17 17 13 eq_refl Hcontext.
    iMod (traced_root _ _ _ _ Hlive with "Hs") as "[Hs Hx]".
    iMod (erase_edge γ _ 17 _ with "Hs") as "Hs"; first done.
    have Hclear : clear_context (bound_after c) 17 = unlinked by destruct c.
    iEval (rewrite Hclear) in "Hs".
    iMod (trace_sweep γ detached_heap (saved_roots c) with "Hs") as "([Hs Hfacts] & _ & _)".
    iDestruct (root_live with "Hs Hx") as %Hok. by iFrame.
  Qed.

  Lemma drop_and_sweep :
    tracing_state γ (with_saved c) (saved_roots c) -∗ root γ 13 ==∗
    tracing_state γ (after_drop c) (owners c) ∗ retired γ 13.
  Proof.
    iIntros "[Hs Hfacts] Hx".
    iDestruct (root_live with "Hs Hx") as %(d & Hd).
    iMod (traced_drop _ _ (owners c) _ with "[$Hs $Hfacts] Hx") as "[Hs Hfacts]".
    iDestruct (trace_valid with "Hs") as %[Hheap Hroots].
    iMod (trace_sweep γ (with_saved c) (owners c) with "[$Hs $Hfacts]") as "(Hs & Hretired & _)".
    iModIntro. iFrame "Hs".
    iApply (retired_member γ (candidates (with_saved c) (owners c)) 13 d with "Hretired").
    rewrite candidate_lookup mark_exact //. split; first done. apply no_original_path.
  Qed.
End Sweep.

(* Instantiate the graph with exactly the listed caller roots.
   No external references, weak references or finalizers are added. *)
Theorem saved_lifetime `{!objectsG Σ nat} c :
  bound_answer c = Raised 17 ->
  ⊢ |==> ∃ γ, tracing_state γ (after_drop c) (owners c) ∗
       list_roots γ (owner_slots c) ∗ retired γ 13 ∗ ⌜live (with_saved c) 13⌝.
Proof.
  iIntros (Hcase).
  iMod (bootstrap_graph (Σ:=Σ) _ (owners c) (catch_closed (bound_after c)))
    as (γ) "(Hs & _ & Hrefs)".
  { have Hall : Forall (live (catch_heap (bound_after c))) (owner_slots c)
      by apply check_roots_exact; destruct c; vm_compute.
    intros x Hx. rewrite /owners elem_of_list_to_set_disj in Hx.
    by rewrite Forall_forall in Hall; apply Hall. }
  iMod (read_clear_sweep _ _ Hcase with "Hs") as "(Hs & Hx & %Hlive)".
  iMod (drop_and_sweep _ _ with "Hs Hx") as "[Hs Hdead]".
  iModIntro. iExists γ. iFrame. iSplit; last done.
  by iEval (rewrite /owners roots_from_multiset) in "Hrefs".
Qed.
