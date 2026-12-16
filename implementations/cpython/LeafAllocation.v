From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts
  ConstantCounts ReleaseCounts LinkCounts LeafCounts.

Local Open Scope Z_scope.

Section Allocation.
  Context `{Countable Id}.
  Implicit Types (x y cls : Id) (h : object_heap Id) (roots : gmultiset Id).

  Definition insert_leaf h x cls := <[x := Some (leaf_record cls)]> h.

  Lemma inserted_leaf_valid h x cls :
    h !! x = None -> is_class h cls ->
    record_valid (insert_leaf h x cls) (leaf_record cls).
  Proof.
    intros Hfresh (t & bases & Hcls & Hkind).
    have Hne : x ≠ cls by intros ->; rewrite /object_at Hfresh in Hcls.
    have Hentry : object_at (insert_leaf h x cls) cls t by
      rewrite /insert_leaf /object_at lookup_insert_ne.
    split.
    - intros y [[He|He]|[[key Hkey]|[He|He]]]; simpl in *.
      + subst y. by exists t.
      + contradiction.
      + by rewrite lookup_empty in Hkey.
      + by apply elem_of_nil in He.
      + contradiction.
    - intros y [Hy|Hy]; last done. simpl in Hy. subst y. by exists t, bases.
  Qed.

  Lemma incoming_leaf h x cls :
    h !! x = None ->
    graph_incoming (insert_leaf h x cls) = {[+ cls +]} ⊎ graph_incoming h.
  Proof.
    intros Hfresh. rewrite /insert_leaf (incoming_ordinary _ _ _ [] Hfresh).
    by rewrite list_to_set_disj_nil right_id.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation cells := (count_cell ptr (λ _, outside)).
  Local Notation count := (external_count (λ _, outside)).

  (* Adding a leaf creates one class edge and leaves all previous
     count words unchanged. Keep its own physical count separate. *)
  Lemma add_leaf_counts h roots x cls :
    h !! x = None -> is_class h cls ->
    low_count (ptr cls) (max_int u32) -∗ physical_counts ptr (λ _, outside) h roots -∗
    upper_words ptr h -∗
    low_count (ptr cls) (max_int u32) ∗
    other_counts ptr (λ _, outside) (insert_leaf h x cls) roots x.
  Proof.
    intros Hfresh (t & bases & Hcls & _).
    have Hdel : delete x (insert_leaf h x cls) = h by rewrite /insert_leaf delete_insert_id.
    rewrite /other_counts Hdel /physical_counts /upper_words
      (big_sepM_delete (cells h roots) h cls (Some t) Hcls)
      (big_sepM_delete (cells (insert_leaf h x cls) roots) h cls (Some t) Hcls).
    iIntros "Hsat [Hcls Hcells] Hupper".
    iDestruct "Hcls" as (n _) "Hn".
    iDestruct (low_count_agree with "Hn Hsat") as %->.
    iFrame "Hsat Hupper". iSplitL "Hn".
    - iExists (max_int u32). iFrame. iPureIntro. apply saturation_sticky.
    - iApply (big_sepM_mono with "Hcells"). intros y v Hy.
      have Hne : cls ≠ y by intros ->; rewrite lookup_delete_eq in Hy.
      rewrite /count_cell /external_count (incoming_leaf _ _ _ Hfresh)
        multiplicity_disj_union multiplicity_singleton_ne; last congruence. done.
  Qed.
End Allocation.
