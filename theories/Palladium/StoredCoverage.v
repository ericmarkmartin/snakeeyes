From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing CyclicWeakrefs.
From SnakeEyes.Runtime Require Finalizers.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import StoredRelease.

(* Multiplicities can change, even when all graph observations below
   agree. The profile deliberately exposes no exact reference count. *)
Section Trace.
  Context `{Countable Id}.
  Implicit Types (pins dropped : list Id) (before after : gmultiset Id).

  Definition same_support before after := (dom before : gset Id) = dom after.

  Lemma drop_pinned pins dropped before :
    covered_by pins dropped ->
    list_to_set_disj pins ⊆ before ∖ list_to_set_disj dropped ->
    same_support before (before ∖ list_to_set_disj dropped).
  Proof.
    intros Hcovered Hpins. apply set_eq. intros x. rewrite !gmultiset_elem_of_dom.
    split; last by multiset_solver. intros Hx.
    destruct (decide (x ∈ dropped)) as [Hd|Hd].
    - specialize (Hcovered x Hd). rewrite -elem_of_list_to_set_disj in Hcovered.
      multiset_solver.
    - rewrite -elem_of_list_to_set_disj in Hd. multiset_solver.
  Qed.

  Section Observations.
    Variable before after : gmultiset Id.
    Hypothesis Hsupport : same_support before after.

    Lemma same_trace (h : object_heap Id) :
      mark h before = mark h after ∧ candidates h before = candidates h after ∧
      sweep h before = sweep h after.
    Proof. by rewrite /sweep /candidates /mark Hsupport. Qed.

    Lemma same_finalizers h flags :
      Finalizers.ready (Finalizers.FinalizerWorld h before flags) <->
      Finalizers.ready (Finalizers.FinalizerWorld h after flags).
    Proof.
      unfold Finalizers.ready, Finalizers.armed.
      cbn [Finalizers.graph Finalizers.roots Finalizers.finalizers].
      by rewrite (proj1 (same_trace h)).
    Qed.

    Lemma same_weak_callbacks (w : cyclic_weak Id) allow :
      disconnect w (garbage w before) = disconnect w (garbage w after) ∧
      selected_callbacks allow w (garbage w before) =
        selected_callbacks allow w (garbage w after).
    Proof. by rewrite /garbage (proj1 (proj2 (same_trace (cyclic_heap w)))). Qed.
  End Observations.

  (* Framing an independently owned root rules out retirement during
     later calls. This proof works for any heap and any other owners. *)
  Lemma release_duplicates `{!objectsG Σ Id} γ h before pins dropped :
    covered_by pins dropped ->
    object_store γ h before -∗ list_roots γ pins -∗ list_roots γ dropped ==∗
    let after := before ∖ list_to_set_disj dropped in
    object_store γ h after ∗ list_roots γ pins ∗ ⌜same_support before after⌝.
  Proof.
    iIntros (Hcovered) "Hs Hpins Hdrop".
    iMod (release_list_roots with "Hs Hdrop") as "Hs".
    iDestruct (list_roots_included with "Hs Hpins") as %Hsub.
    iModIntro. iFrame. iPureIntro. exact (drop_pinned _ _ _ Hcovered Hsub).
  Qed.
End Trace.
