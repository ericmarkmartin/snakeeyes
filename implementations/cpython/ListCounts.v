From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage.
From SnakeEyes.CPython Require Import Increment ReferenceCounts CountWord ReleaseCounts
  LinkCounts ListRollback.

Local Open Scope Z_scope.

Section Edges.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x y : Id) (header : sequence_header Id)
    (items : list Id) (d : object_record Id).

  Definition list_record header items :=
    sequence_record header (Published ListPayload items).

  Lemma list_record_edges header items :
    record_edges (list_record header items) =
      (sequence_class header :: (map_to_list (sequence_attributes header)).*2 ++
        items ++ sequence_extras header)%list.
  Proof.
    rewrite /list_record /sequence_record /= occupied_full /record_edges /=.
    by rewrite app_nil_r.
  Qed.

  Lemma incoming_existing h x d :
    object_at h x d ->
    graph_incoming h = list_to_set_disj (record_edges d) ⊎ graph_incoming (delete x h).
  Proof.
    intros Hx. rewrite -(incoming_insert (delete x h) x d); last by rewrite lookup_delete_eq.
    by rewrite insert_delete_id.
  Qed.

  Lemma incoming_append h x y header items :
    object_at h x (list_record header items) ->
    graph_incoming (<[x := Some (list_record header (items ++ [y]))]> h) =
      graph_incoming h ⊎ {[+ y +]}.
  Proof.
    intros Hx.
    rewrite (incoming_existing _ x (list_record header (items ++ [y])) (lookup_insert_eq _ _ _))
      delete_insert_eq (incoming_existing _ _ _ Hx) !list_record_edges /=.
    rewrite !list_to_set_disj_app /=. apply gmultiset_eq. intros z.
    rewrite !multiplicity_disj_union multiplicity_empty Nat.add_0_r !Nat.add_assoc.
    by do 2 rewrite (Nat.add_comm _ (multiplicity z {[+ y +]})) !Nat.add_assoc.
  Qed.
End Edges.

Section Counts.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Implicit Types (h : object_heap Id) (x y : Id) (header : sequence_header Id)
    (items : list Id) (roots : gmultiset Id).
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  Lemma transfer_append h roots x y header items :
    object_at h x (list_record header items) ->
    let after := <[x := Some (list_record header (items ++ [y]))]> h in
    counts h (roots ⊎ {[+ y +]}) -∗ upper_words ptr h -∗
    counts after roots ∗ upper_words ptr after.
  Proof.
    intros Hx after. have Hin := incoming_append _ _ y _ _ Hx.
    have Hcounts : ∀ z d, count_cell ptr (λ _, outside) h (roots ⊎ {[+ y +]}) z d =
      count_cell ptr (λ _, outside) after roots z d.
    { intros z [d|]; last done.
      rewrite /count_cell /external_count /after Hin !multiplicity_disj_union.
      replace (outside z + (multiplicity z (graph_incoming h) + multiplicity z {[+ y +]}) +
        multiplicity z roots)%nat with
        (outside z + multiplicity z (graph_incoming h) +
         (multiplicity z roots + multiplicity z {[+ y +]}))%nat by lia. done. }
    rewrite /physical_counts /upper_words.
    rewrite (big_sepM_delete _ h x _ Hx) (big_sepM_delete (upper_cell ptr) h x _ Hx).
    iIntros "[Hx Hrest] [Hhi Hothers]".
    rewrite /after !big_sepM_insert_delete. iSplitL "Hx Hrest".
    - iSplitL "Hx"; first by rewrite -Hcounts.
      iApply (big_sepM_mono with "Hrest"). intros z d Hz. by rewrite Hcounts.
    - by iFrame.
  Qed.

  (* Both outcomes use the same permissions on the pair of count
     words. A successful retain prepares one additional graph edge.
     Failure restores the old multiplicity, including immortal counts. *)
  Lemma open_append_count h roots y :
    live h y -> counts h roots -∗ upper_words ptr h -∗
    ∃ k, ⌜0 < k ≤ max_int u32⌝ ∗ low_count (ptr y) k ∗ upper_half (ptr y) ∗
      ((low_count (ptr y) (rollback_count k) -∗ upper_half (ptr y) -∗
        counts h roots ∗ upper_words ptr h) ∧
       (low_count (ptr y) (incremented k) -∗ upper_half (ptr y) -∗
        counts h (roots ⊎ {[+ y +]}) ∗ upper_words ptr h)).
  Proof.
    intros [d Hy].
    iIntros "Hcounts Hupper".
    iEval (rewrite /physical_counts (big_sepM_delete _ h y _ Hy)) in "Hcounts".
    iEval (rewrite /upper_words (big_sepM_delete _ h y _ Hy)) in "Hupper".
    iDestruct "Hcounts" as "[Hcount Hrest]". iDestruct "Hupper" as "[Hhi Hothers]".
    iDestruct "Hcount" as (k Hmatch) "Hlo". iExists k. iFrame "Hlo Hhi".
    iSplit; first by iPureIntro; destruct Hmatch. iSplit.
    - iIntros "Hlo Hhi". rewrite /physical_counts /upper_words (big_sepM_delete _ h y _ Hy)
        (big_sepM_delete (upper_cell ptr) h y _ Hy). iFrame "Hrest Hhi Hothers". iExists (rollback_count k). iFrame.
      iPureIntro. by apply rollback_matches.
    - iIntros "Hlo Hhi". rewrite /physical_counts /upper_words (big_sepM_delete _ h y _ Hy)
        (big_sepM_delete (upper_cell ptr) h y _ Hy). iFrame "Hhi Hothers". iSplitL "Hlo".
      + iExists (incremented k). iFrame. iPureIntro.
        rewrite multiplicity_disj_union multiplicity_singleton_eq.
        rewrite Nat.add_1_r Nat.add_succ_r. by apply count_increment.
      + iApply (big_sepM_mono with "Hrest"). intros z entry Hz.
        apply lookup_delete_Some in Hz as [Hne _].
        rewrite /count_cell multiplicity_disj_union multiplicity_singleton_ne; last congruence.
        by rewrite Nat.add_0_r.
  Qed.
End Counts.
