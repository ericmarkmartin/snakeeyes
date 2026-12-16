From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage SequenceProducts.
From SnakeEyes.CPython Require Import Increment ReferenceCounts LinkCounts.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* A tuple's item edges are carried by its TupleItems payload. They
     contribute exactly the same multiplicities as explicit strong fields,
     even when an element occurs in several slots. *)
  Lemma tuple_link_counts (h : object_heap Id) roots x cls (items : list Id) :
    heap_closed h -> (∀ y, y ∈ roots -> live h y) -> h !! x = None -> outside x = 0%nat ->
    (∀ y, y ∈ items -> live h y) -> is_class h cls ->
    counts h (roots ⊎ list_to_set_disj items) -∗
    low_count (ptr x) 1 -∗ low_count (ptr cls) (max_int u32) -∗
    counts (<[x := Some (ObjectRecord cls (TupleItems items) ∅ [])]> h) (roots ⊎ {[+ x +]}).
  Proof.
    intros Hclosed Hroots Hfresh Houtside Hitems Hclass.
    have Hall : ∀ y, y ∈ roots ⊎ list_to_set_disj items -> live h y.
    { intros y Hy. rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj in Hy.
      destruct Hy; auto. }
    have Hsub : list_to_set_disj items ⊆ roots ⊎ list_to_set_disj items by multiset_solver.
    have Hafter : roots_after_link (roots ⊎ list_to_set_disj items) x items = roots ⊎ {[+ x +]}.
    { rewrite /roots_after_link. multiset_solver. }
    have Hsame :
      graph_incoming (<[x := Some (ObjectRecord cls Ordinary ∅ items)]> h) =
      graph_incoming (<[x := Some (ObjectRecord cls (TupleItems items) ∅ [])]> h).
    { by rewrite !incoming_insert // /record_edges /= app_nil_r. }
    iIntros "Hcounts Hnew Hsat".
    iDestruct (link_counts ptr outside _ _ _ _ _ Hclosed Hall Hfresh Houtside Hsub Hclass
      with "Hcounts Hnew Hsat") as "Hcounts".
    rewrite Hafter /physical_counts !big_sepM_insert // /count_cell /external_count Hsame.
    done.
  Qed.
End Counts.
