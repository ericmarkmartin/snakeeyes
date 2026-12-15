From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CPython Require Import Increment ReferenceCounts ConstantCounts.

Section Graph.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (d : object_record Id) (x y : Id) (roots : gmultiset Id).

  Lemma incoming_insert h x d :
    h !! x = None ->
    graph_incoming (<[x := Some d]> h) =
      list_to_set_disj (record_edges d) ⊎ graph_incoming h.
  Proof.
    intros Hfresh. rewrite /graph_incoming (map_to_list_insert h x (Some d) Hfresh).
    simpl. by rewrite list_to_set_disj_app assoc_L.
  Qed.

  Lemma incoming_fresh h roots x :
    heap_closed h -> (∀ y, y ∈ roots -> live h y) -> h !! x = None ->
    multiplicity x roots = 0%nat /\ multiplicity x (graph_incoming h) = 0%nat.
  Proof.
    intros Hclosed Hroot Hfresh.
    have Hdead : ¬live h x by intros [d Hx]; rewrite /object_at Hfresh in Hx.
    have Hnr : x ∉ roots by intros Hx; apply Hdead, Hroot.
    have Hne : x ∉ graph_incoming h.
    { rewrite graph_incoming_spec. intros (y & d & Hy & Hedge).
      apply Hdead. by apply (proj1 (Hclosed _ _ Hy)). }
    multiset_solver.
  Qed.

  Lemma incoming_ordinary h x cls (refs : list Id) :
    h !! x = None ->
    graph_incoming (<[x := Some (ObjectRecord cls Ordinary ∅ refs)]> h) =
      ({[+ cls +]} ⊎ list_to_set_disj refs) ⊎ graph_incoming h.
  Proof.
    intros Hfresh. rewrite incoming_insert // /record_edges /= map_to_list_empty /=.
    by rewrite app_nil_r.
  Qed.

  Definition roots_after_link roots x (refs : list Id) :=
    (roots ∖ list_to_set_disj refs) ⊎ {[+ x +]}.

  Lemma incoming_transfer h roots x cls (refs : list Id) y :
    h !! x = None -> list_to_set_disj refs ⊆ roots -> y ≠ x -> y ≠ cls ->
    (multiplicity y (graph_incoming (<[x := Some (ObjectRecord cls Ordinary ∅ refs)]> h)) +
      multiplicity y (roots_after_link roots x refs))%nat =
    (multiplicity y (graph_incoming h) + multiplicity y roots)%nat.
  Proof.
    intros Hfresh Hrefs Hx Hcls. rewrite incoming_ordinary // /roots_after_link.
    pose proof (Hrefs y). rewrite !multiplicity_disj_union multiplicity_difference !multiplicity_singleton_ne;
      first lia; congruence.
  Qed.

  Lemma incoming_new h roots x cls (refs : list Id) :
    heap_closed h -> (∀ y, y ∈ roots -> live h y) ->
    h !! x = None -> list_to_set_disj refs ⊆ roots -> is_class h cls ->
    (multiplicity x (graph_incoming (<[x := Some (ObjectRecord cls Ordinary ∅ refs)]> h)) +
      multiplicity x (roots_after_link roots x refs))%nat = 1%nat.
  Proof.
    intros Hclosed Hroots Hfresh Hrefs (d & bases & Hd & _).
    have Hne : x ≠ cls by intros <-; rewrite /object_at Hfresh in Hd.
    destruct (incoming_fresh _ _ _ Hclosed Hroots Hfresh) as [Hroot Hin].
    pose proof (Hrefs x). rewrite incoming_ordinary // /roots_after_link !multiplicity_disj_union.
    rewrite multiplicity_difference multiplicity_singleton_eq multiplicity_singleton_ne; [lia|congruence].
  Qed.
End Graph.

Section Counts.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* Installing strong fields reclassifies each retained
     root as an incoming edge. The type object receives one extra edge
     without a physical write because this static type is saturated. *)
  Lemma link_counts (h : object_heap Id) roots x cls (refs : list Id) :
    heap_closed h -> (∀ y, y ∈ roots -> live h y) -> h !! x = None -> outside x = 0%nat ->
    list_to_set_disj refs ⊆ roots -> is_class h cls ->
    counts h roots -∗ low_count (ptr x) 1 -∗ low_count (ptr cls) (max_int u32) -∗
    counts (<[x := Some (ObjectRecord cls Ordinary ∅ refs)]> h) (roots_after_link roots x refs).
  Proof.
    iIntros (Hclosed Hroots Hfresh Houtside Hrefs Hclass) "Hold Hnew Hsat".
    pose proof (incoming_new _ _ _ _ _ Hclosed Hroots Hfresh Hrefs Hclass) as Hcount.
    destruct Hclass as (d & bases & Hd & _).
    rewrite /physical_counts big_sepM_insert //.
    iSplitL "Hnew".
    - iExists 1%Z. iFrame. iPureIntro. rewrite /external_count Houtside Nat.add_0_l Hcount.
      by split; [change (max_int u32) with 4294967295; lia|left].
    - rewrite !(big_sepM_delete _ h cls (Some d) Hd).
      iDestruct "Hold" as "[Hcls Hold]". iSplitL "Hcls Hsat".
      + iDestruct "Hcls" as (n _) "Hcls". iDestruct (low_count_agree with "Hcls Hsat") as %->.
        iExists (max_int u32). iFrame "Hcls". iPureIntro. apply saturation_sticky.
      + iApply (big_sepM_mono with "Hold"). intros y entry Hy.
        apply lookup_delete_Some in Hy as [Hne Hy].
        have Hnot : y ≠ x by intros Heq; rewrite Heq Hfresh in Hy.
        pose proof (incoming_transfer _ _ _ _ _ _ Hfresh Hrefs Hnot (not_eq_sym Hne)) as Htotal.
        rewrite /count_cell /external_count -!Nat.add_assoc Htotal. done.
  Qed.
End Counts.
