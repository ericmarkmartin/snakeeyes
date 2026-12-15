From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts
  ListCounts ListReverseApi ListSetWrite.

Local Open Scope Z_scope.

Lemma replace_permutation {A : Type} (xs : list A) i old q :
  at_index xs i = Some old -> xs ++ [q] ≡ₚ replace_at xs i q ++ [old].
Proof.
  intros Hindex. have Hlookup := at_index_lookup _ _ _ Hindex.
  rewrite /replace_at -{1}(take_drop_middle _ _ _ Hlookup) -!app_assoc.
  apply Permutation_app_head. simpl.
  transitivity (old :: q :: drop (S (Z.to_nat i)) xs).
  - apply perm_skip. symmetry. apply Permutation_cons_append.
  - eapply Permutation_trans; first apply perm_swap.
    apply perm_skip. apply Permutation_cons_append.
Qed.

Section Counts.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x y old : Id) (header : sequence_header Id)
    (items : list Id) (roots : gmultiset Id).

  Lemma incoming_replace h x y old header items i :
    object_at h x (list_record header items) -> at_index items i = Some old ->
    let after := <[x := Some (list_record header (replace_at items i y))]> h in
    graph_incoming h ⊎ {[+ y +]} = graph_incoming after ⊎ {[+ old +]}.
  Proof.
    intros Hx Hindex after.
    have Hafter : object_at after x (list_record header (replace_at items i y))
      by rewrite /object_at /after lookup_insert_eq.
    rewrite -(incoming_append _ _ y _ _ Hx) -(incoming_append _ _ old _ _ Hafter).
    rewrite /after insert_insert_eq. symmetry.
    have Hperm := replace_permutation _ _ _ y Hindex.
    have Happend : object_at (<[x := Some (list_record header (items ++ [y]))]> h)
      x (list_record header (items ++ [y])) by rewrite /object_at lookup_insert_eq.
    have Hz := incoming_reorder _ _ _ _ _ Happend Hperm.
    by rewrite insert_insert_eq in Hz.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* Before the destructor runs, the new root is already an edge and
     the displaced edge has become one root. Neither physical count
     changes during this exchange, even when the identities coincide. *)
  Lemma transfer_replace h roots x y old header items i :
    object_at h x (list_record header items) -> at_index items i = Some old ->
    y ∈ roots ->
    let after := <[x := Some (list_record header (replace_at items i y))]> h in
    counts h roots -∗ upper_words ptr h -∗
    counts after (exchanged roots y (Some old)) ∗ upper_words ptr after.
  Proof.
    intros Hx Hindex Hy after. have Hin := incoming_replace _ _ y _ _ _ _ Hx Hindex.
    have Hcounts : ∀ z d, count_cell ptr (λ _, outside) h roots z d =
      count_cell ptr (λ _, outside) after (exchanged roots y (Some old)) z d.
    { intros z [d|]; last done.
      have Hedge := f_equal (multiplicity z) Hin.
      rewrite !multiplicity_disj_union in Hedge.
      have Hle : (multiplicity z {[+ y +]} ≤ multiplicity z roots)%nat.
      { destruct (decide (z = y)) as [->|Hne].
        - rewrite multiplicity_singleton_eq. rewrite elem_of_multiplicity in Hy. lia.
        - rewrite multiplicity_singleton_ne; [lia|congruence]. }
      rewrite /count_cell /external_count /exchanged !multiplicity_disj_union multiplicity_difference.
      replace (outside z + multiplicity z (graph_incoming after) +
        (multiplicity z roots - multiplicity z {[+ y +]} + multiplicity z {[+ old +]}))%nat
        with (outside z + multiplicity z (graph_incoming h) + multiplicity z roots)%nat
        by (rewrite /after; lia). done. }
    rewrite /physical_counts /upper_words.
    rewrite (big_sepM_delete _ h x _ Hx) (big_sepM_delete (upper_cell ptr) h x _ Hx).
    iIntros "[Hx Hrest] [Hhi Hothers]".
    rewrite /after !big_sepM_insert_delete. iSplitL "Hx Hrest".
    - iSplitL "Hx"; first by rewrite -Hcounts.
      iApply (big_sepM_mono with "Hrest"). intros z d Hz. by rewrite Hcounts.
    - by iFrame.
  Qed.
End Counts.
