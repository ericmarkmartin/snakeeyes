From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CPython Require Import Increment ReferenceCounts ReleaseCounts
  ConstantCounts ListCounts.

Local Open Scope Z_scope.

(* An ordinary object with no attributes or owned members. Its only
   edge points to its type. A capsule's raw payload and context are
   borrowed addresses, so they contribute no edges to this record. *)
Definition leaf_record {Id} (cls : Id) := ObjectRecord cls Ordinary ∅ [].

Section Counts.
  Context `{Countable Id}.
  Implicit Types (x y cls : Id) (h : object_heap Id) (roots : gmultiset Id).

  Lemma incoming_retirement h x :
    graph_incoming (<[x := None]> h) = graph_incoming (delete x h).
  Proof.
    rewrite -(insert_delete_eq h x None) /graph_incoming.
    by rewrite (map_to_list_insert _ _ _ (lookup_delete_eq h x)).
  Qed.

  Lemma leaf_incoming h x cls :
    object_at h x (leaf_record cls) ->
    graph_incoming h = {[+ cls +]} ⊎ graph_incoming (<[x := None]> h).
  Proof.
    intros Hx. rewrite (incoming_existing _ _ _ Hx) incoming_retirement.
    rewrite /leaf_record /record_edges /= map_to_list_empty /=. multiset_solver.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (count_cell ptr (λ _, outside)).

  (* On retirement the former outgoing edges may become independent
     temporary roots. Only the static type edge disappears. *)
  Definition static_balance h roots x cls after :=
    graph_incoming h ⊎ roots =
      {[+ cls +]} ⊎ (graph_incoming (<[x := None]> h) ⊎ after).

  Lemma static_total h roots x cls after y :
    static_balance h roots x cls after -> cls ≠ y ->
    (external_count (λ _, outside) h y + multiplicity y roots)%nat =
      (external_count (λ _, outside) (<[x := None]> h) y + multiplicity y after)%nat.
  Proof.
    intros Hin Hne. have Hcount := f_equal (multiplicity y) Hin.
    rewrite !multiplicity_disj_union multiplicity_singleton_ne in Hcount; last congruence.
    by rewrite /external_count -!Nat.add_assoc Hcount.
  Qed.

  Lemma other_static_cells h roots x cls after :
    static_balance h roots x cls after ->
    ([∗ map] y ↦ d ∈ delete cls (delete x h), counts h roots y d) -∗
    [∗ map] y ↦ d ∈ delete cls (delete x h), counts (<[x := None]> h) after y d.
  Proof.
    iIntros (Hin) "Hcells". iApply (big_sepM_mono with "Hcells"). intros y d Hy.
    have Hne : cls ≠ y. { intros ->. rewrite lookup_delete_eq in Hy. discriminate. }
    by rewrite /count_cell (static_total _ _ _ _ _ _ Hin Hne).
  Qed.

  Lemma static_leaf h roots x cls :
    object_at h x (leaf_record cls) -> static_balance h roots x cls roots.
  Proof. intros Hx. rewrite /static_balance (leaf_incoming _ _ _ Hx). multiset_solver. Qed.

  Lemma other_leaf_cells h roots x cls :
    object_at h x (leaf_record cls) ->
    ([∗ map] y ↦ d ∈ delete cls (delete x h), counts h roots y d) -∗
    [∗ map] y ↦ d ∈ delete cls (delete x h), counts (<[x := None]> h) roots y d.
  Proof. intros Hx. by apply other_static_cells, static_leaf. Qed.

  (* A second share pins the type count at the immortal value. It
     justifies removal of the logical class edge without a decrement.
     No other reference count may be changed by this retirement. *)
  Lemma retire_static_counts h roots x cls after :
    live (delete x h) cls -> static_balance h roots x cls after ->
    low_count (ptr cls) (max_int u32) -∗ other_counts ptr (λ _, outside) h roots x -∗
    low_count (ptr cls) (max_int u32) ∗
    physical_counts ptr (λ _, outside) (<[x := None]> h) after ∗
    upper_words ptr (<[x := None]> h).
  Proof.
    intros [t Hentry] Hin.
    iIntros "Hsat [Hcells Hupper]".
    rewrite /physical_counts /upper_words !big_sepM_insert_delete.
    iFrame "Hupper".
    rewrite (big_sepM_delete (counts h roots) _ _ _ Hentry)
      (big_sepM_delete (counts (<[x := None]> h) after) _ _ _ Hentry).
    iDestruct "Hcells" as "[Hcls Hrest]".
    iDestruct "Hcls" as (n _) "Hn".
    iDestruct (low_count_agree with "Hn Hsat") as %->.
    iFrame "Hsat". iSplit; first done.
    iSplitL "Hn".
    - iExists (max_int u32). iFrame. iPureIntro. apply saturation_sticky.
    - by iApply (other_static_cells with "Hrest").
  Qed.

  Lemma retire_leaf_counts h roots x cls :
    object_at h x (leaf_record cls) -> heap_closed h ->
    low_count (ptr cls) (max_int u32) -∗ other_counts ptr (λ _, outside) h roots x -∗
    low_count (ptr cls) (max_int u32) ∗
    physical_counts ptr (λ _, outside) (<[x := None]> h) roots ∗
    upper_words ptr (<[x := None]> h).
  Proof.
    intros Hx Hclosed. apply retire_static_counts; last by apply static_leaf.
    destruct (proj2 (Hclosed x _ Hx) cls (or_introl eq_refl)) as (t & bases & Hcls & Hkind).
    have Hne : x ≠ cls.
    { intros ->. unfold object_at in *. simplify_eq. }
    exists t. by rewrite /object_at lookup_delete_ne.
  Qed.
End Counts.
