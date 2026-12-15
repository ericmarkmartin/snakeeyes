From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing.
From SnakeEyes.Iris Require Import Ownership Collection.

Section Tracing.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id) (roots : gmultiset Id) (x y : Id).

  Lemma trace_valid γ h roots :
    object_store γ h roots -∗ ⌜heap_closed h /\ rooted h roots⌝.
  Proof. iIntros "(%Hheap & %Hroot & _)". done. Qed.

  Lemma root_marked γ h roots x :
    object_store γ h roots -∗ root γ x -∗ ⌜x ∈ mark h roots⌝.
  Proof.
    iIntros "Hs Hx". iDestruct (trace_valid with "Hs") as %[Hheap Hroot].
    iDestruct (root_present with "Hs Hx") as %Hx.
    iPureIntro. apply (mark_exact _ _ Hheap Hroot), ReachRoot. done.
  Qed.

  (* A binding needs full facts only for records being reclaimed. *)
  Lemma trace_collect γ h roots :
    object_store γ h roots -∗ group_facts γ (candidates h roots) ==∗
    object_store γ (sweep h roots) roots ∗ retired_facts γ (candidates h roots) ∗
    ⌜forall x, live (sweep h roots) x <-> reaches h roots x⌝.
  Proof.
    iIntros "Hs Hfacts". iDestruct (trace_valid with "Hs") as %[Hheap Hroot].
    iMod (collect_all_unreachable _ _ _ _ (candidates_exact h roots Hheap Hroot)
      with "Hs Hfacts") as "(Hs & Hdead & _)".
    iModIntro. iFrame. iPureIntro. intros x. by apply sweep_live.
  Qed.

  (* An exclusive graph owner can compute and split the candidate
     facts internally, retaining exactly the surviving records. *)
  Definition tracing_state γ h roots : iProp Σ :=
    (object_store γ h roots ∗ group_facts γ (records h))%I.

  Lemma trace_sweep γ h roots :
    tracing_state γ h roots ==∗ tracing_state γ (sweep h roots) roots ∗
    retired_facts γ (candidates h roots) ∗
    ⌜sweep (sweep h roots) roots = sweep h roots⌝.
  Proof.
    iIntros "[Hs Hfacts]". iDestruct (trace_valid with "Hs") as %[Hheap Hroots].
    destruct (sweep_partition h roots) as [Hsplit Hrecords].
    iEval (rewrite /group_facts Hrecords big_sepM_union //) in "Hfacts".
    iDestruct "Hfacts" as "[Hdead Hsurvive]".
    iMod (trace_collect with "Hs Hdead") as "(Hs & Hretired & _)".
    iModIntro. iFrame. iPureIntro. by apply sweep_idempotent.
  Qed.

  Lemma rescued_descendant γ h roots x y :
    live h x -> reaches h {[+ x +]} y ->
    let more := roots ⊎ {[+ x +]} in
    tracing_state γ h roots ==∗
    tracing_state γ (sweep h more) more ∗ root γ x ∗
    retired_facts γ (candidates h more) ∗ ⌜live (sweep h more) y⌝.
  Proof.
    iIntros (Hx Hpath more) "[Hs Hfacts]".
    iDestruct (trace_valid with "Hs") as %[Hheap Hroot].
    iMod (root_acquire _ _ _ _ Hx with "Hs") as "[Hs Hx]".
    iMod (trace_sweep γ h more with "[$Hs $Hfacts]") as "(Hs & Hdead & _)".
    iModIntro. iFrame. iPureIntro. by apply rescue_path.
  Qed.
End Tracing.

(* Executable checks on the two-object cycle in Iris.Collection. *)
Example cycle_unrooted :
  candidates Cycle.heap {[+ 0 +]} !! 1 = Some (Cycle.points_to 2) /\
  candidates Cycle.heap {[+ 0 +]} !! 2 = Some (Cycle.points_to 1).
Proof. vm_compute. by split. Qed.

Example cycle_rescued :
  let roots := {[+ 0 +]} ⊎ {[+ 1 +]} in
  candidates Cycle.heap roots !! 1 = None /\ candidates Cycle.heap roots !! 2 = None /\
  size (mark Cycle.heap roots) = 3.
Proof. vm_compute. by repeat split. Qed.
