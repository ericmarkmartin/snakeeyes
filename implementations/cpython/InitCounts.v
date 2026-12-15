From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import ObjectInit Ownership.
From SnakeEyes.CPython Require Import Increment ReferenceCounts FreshStorage LinkCounts.

Local Open Scope Z_scope.

Section Counts.
  Context `{!refinedcG Σ}.
  Local Notation counts := (physical_counts (λ p : loc, p) (λ _ _, 0%nat)).

  (* The increment performed by _PyObject_Init supplies one temporary
     class root. Installation turns it into the new instance's class
     edge and assigns the new object's initial count to the caller. *)
  Lemma instance_counts (h : object_heap loc) roots p cls :
    heap_closed h -> (∀ y, y ∈ roots -> live h y) -> h !! p = None -> is_class h cls ->
    counts h (roots ⊎ {[+ cls +]}) -∗ low_count p 1 -∗
    counts (<[p := Some (bare_instance cls)]> h) (roots ⊎ {[+ p +]}).
  Proof.
    iIntros (Hclosed Hroots Hfresh Hclass) "Hold Hnew".
    destruct (incoming_fresh _ _ _ Hclosed Hroots Hfresh) as [Hroot Hin].
    have Hne : p ≠ cls.
    { destruct Hclass as (d & bases & Hd & _). intros <-. by rewrite /object_at Hfresh in Hd. }
    rewrite /physical_counts big_sepM_insert //.
    iSplitL "Hnew".
    - iExists 1%Z. iFrame. iPureIntro.
      rewrite /external_count /bare_instance incoming_ordinary //.
      rewrite !multiplicity_disj_union multiplicity_singleton_eq
        (multiplicity_singleton_ne p cls Hne) Hin Hroot /= multiplicity_empty.
      by split; [change (max_int u32) with 4294967295; lia|left].
    - iApply (big_sepM_mono with "Hold"). intros y entry Hy.
      have Hneq : y ≠ p by intros ->; rewrite Hfresh in Hy.
      have Hsame :
        (multiplicity y (graph_incoming (<[p := Some (bare_instance cls)]> h)) +
           multiplicity y (roots ⊎ {[+ p +]}))%nat =
        (multiplicity y (graph_incoming h) + multiplicity y (roots ⊎ {[+ cls +]}))%nat.
      { rewrite /bare_instance incoming_ordinary // !multiplicity_disj_union
          (multiplicity_singleton_ne y p Hneq) /= multiplicity_empty. lia. }
      rewrite /count_cell /external_count -!Nat.add_assoc Hsame. done.
  Qed.
End Counts.
