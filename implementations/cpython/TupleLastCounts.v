From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts ConstantCounts
  LinkCounts ReleaseCounts.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation others := (other_counts ptr (λ _, outside)).
  Local Notation count := (external_count (λ _, outside)).
  Implicit Types (h : object_heap Id) (roots : gmultiset Id) (x old cls : Id).

  (* As in tuple_link_counts, exchange the new contents' roots for
     edges. Here the old element's exact count stays outside the map.
     The transfer must not introduce an edge to it. *)
  Lemma tuple_link_others h roots x old cls (ys : list Id) :
    heap_closed h -> (∀ z, z ∈ roots -> live h z) -> h !! x = None -> outside x = 0%nat ->
    (∀ z, z ∈ ys -> live h z) -> is_class h cls ->
    old ≠ x -> old ≠ cls -> old ∉ ys -> count h old = 0%nat ->
    let after := <[x := Some (ObjectRecord cls (TupleItems ys) ∅ [])]> h in
    others h (roots ⊎ list_to_set_disj ys) old -∗
    low_count (ptr x) 1 -∗ upper_half (ptr x) -∗ low_count (ptr cls) (max_int u32) -∗
    ⌜count after old = 0%nat⌝ ∗ others after (roots ⊎ {[+ x +]}) old.
  Proof.
    iIntros (Hclosed Hroots Hfresh Hout Hlive Hcls Hx Htype Hnone Hzero after)
      "[Hcells Hupper] Hlo Hhi Hsat".
    have Hall : ∀ z, z ∈ roots ⊎ list_to_set_disj ys -> live h z.
    { intros z Hz. rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj in Hz.
      destruct Hz; auto. }
    have Hsub : list_to_set_disj ys ⊆ roots ⊎ list_to_set_disj ys by multiset_solver.
    have Hnext : roots_after_link (roots ⊎ list_to_set_disj ys) x ys = roots ⊎ {[+ x +]}.
    { rewrite /roots_after_link. multiset_solver. }
    have Hin : graph_incoming after =
      graph_incoming (<[x := Some (ObjectRecord cls Ordinary ∅ ys)]> h).
    { by rewrite /after !incoming_insert // /record_edges /= app_nil_r. }
    iSplit.
    { iPureIntro. rewrite /count /external_count Hin incoming_ordinary // !multiplicity_disj_union
        multiplicity_singleton_ne; last congruence.
      have Hmiss : old ∉ (list_to_set_disj ys : gmultiset Id).
      { intros HinOld. apply Hnone. by apply elem_of_list_to_set_disj. }
      rewrite elem_of_multiplicity in Hmiss. rewrite /external_count in Hzero. lia. }
    have Hfresh' : delete old h !! x = None by rewrite lookup_delete_ne.
    rewrite /other_counts /after delete_insert_ne // !big_sepM_insert //.
    iFrame "Hhi Hupper". iSplitL "Hlo".
    - iExists 1. iFrame. iPureIntro. rewrite /external_count Hout Nat.add_0_l Hin -Hnext
        (incoming_new _ _ _ _ _ Hclosed Hall Hfresh Hsub Hcls).
      by split; last left.
    - destruct Hcls as (t & bases & Hd & _).
      have Hentry : delete old h !! cls = Some (Some t) by rewrite lookup_delete_ne.
      rewrite !(big_sepM_delete _ _ _ _ Hentry).
      iDestruct "Hcells" as "[Hcls Hcells]". iSplitL "Hcls Hsat".
      + iDestruct "Hcls" as (n _) "Hcls". iDestruct (low_count_agree with "Hcls Hsat") as %->.
        iExists (max_int u32). iFrame. iPureIntro. apply saturation_sticky.
      + iApply (big_sepM_mono with "Hcells"). intros z entry Hz.
        have Hne : z ≠ cls by intros ->; rewrite lookup_delete_eq in Hz.
        have Hnot : z ≠ x by intros ->; rewrite lookup_delete_ne // Hfresh' in Hz; congruence.
        have Htotal := incoming_transfer _ _ _ _ _ _ Hfresh Hsub Hnot Hne.
        by rewrite /count_cell /external_count Hin -Hnext -!Nat.add_assoc Htotal.
  Qed.
End Counts.
