From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage SequenceCopies.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode ReleaseCounts
  ListCounts BulkCounts RepeatHelpersCode ListRepeatSlot ListRepeatLoop.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Implicit Types (w : sequence_world Id) (h : object_heap Id) (x y : Id)
    (header : sequence_header Id) (items extra : list Id) (roots : gmultiset Id).
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* These multiplicities are temporarily charged to the count cells.
     The client holds the same logical roots throughout the extension. *)
  Lemma repeat_adds_run l check w roots items n R :
    1 < n -> items_live w items ->
    budgeted_items outside (sequence_heap w) roots items (Z.to_nat (n-1)) ->
    fntbl_entry (rl_add l) (impl__Py_RefcntAdd check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    counts (sequence_heap w) roots -∗ upper_words ptr (sequence_heap w) -∗
    (counts (sequence_heap w) (roots ⊎ bulk_edges items (Z.to_nat (n-1))) -∗
      upper_words ptr (sequence_heap w) -∗ R) -∗
    repeat_adds l (ptr <$> items) n R.
  Proof.
    intros Hn. set k := Z.to_nat (n-1). revert roots.
    induction items as [|x rest IH]; intros roots Hlive Hbudget;
      iIntros "#Hadd #Hcheck Hcounts Hupper Hnext".
    - have Hnil : roots ⊎ bulk_edges [] k = roots.
      { apply gmultiset_eq. intros y.
        rewrite multiplicity_disj_union bulk_edges_count list_to_set_disj_nil multiplicity_empty.
        lia. }
      iEval (rewrite Hnil) in "Hnext". by iApply ("Hnext" with "Hcounts Hupper").
    - destruct (budgeted_step _ _ _ _ _ _ Hbudget) as [Hx Hrest].
      rewrite fmap_cons. iIntros (v Hv). have Hk : n - 1 = Z.of_nat k by unfold k; lia.
      rewrite Hk in Hv.
      iPoseProof (wp_bulk_add ptr outside (rl_add l) check (sequence_heap w) roots x v k
        (Hlive x ltac:(apply elem_of_cons; by left)) Hv Hx
        with "Hadd Hcheck Hcounts Hupper") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (u) "[Hcounts Hupper]".
      have Htail : items_live w rest.
      { intros y Hy. apply Hlive, elem_of_cons. by right. }
      iApply (IH _ Htail Hrest with "Hadd Hcheck Hcounts Hupper [Hnext]").
      by iEval (rewrite bulk_edges_cons assoc) in "Hnext".
  Qed.

  Lemma transfer_extend h roots x header items extra :
    object_at h x (list_record header items) ->
    let after := <[x := Some (list_record header (items ++ extra))]> h in
    counts h (roots ⊎ list_to_set_disj extra) -∗ upper_words ptr h -∗
    counts after roots ∗ upper_words ptr after.
  Proof.
    revert h items. induction extra as [|y rest IH]; intros h items Hx; cbn zeta.
    - rewrite app_nil_r insert_id; last exact Hx.
      rewrite list_to_set_disj_nil right_id. by iIntros "$ $".
    - have Hswap : roots ⊎ list_to_set_disj (y :: rest) =
          (roots ⊎ list_to_set_disj rest) ⊎ {[+ y +]}.
      { apply gmultiset_eq. intros z.
        rewrite list_to_set_disj_cons !multiplicity_disj_union. lia. }
      rewrite Hswap. iIntros "Hcounts Hupper".
      iDestruct (transfer_append ptr outside _ _ x y _ _ Hx
        with "Hcounts Hupper") as "[Hcounts Hupper]".
      iPoseProof (IH _ (items ++ [y]) (lookup_insert_eq h x _)
        with "Hcounts Hupper") as "Hafter".
      by iEval (rewrite insert_insert_eq -app_assoc) in "Hafter".
  Qed.

  Lemma transfer_repeat h roots x header items n :
    1 < n -> object_at h x (list_record header items) ->
    let after := <[x := Some (list_record header (repeat_items n items))]> h in
    counts h (roots ⊎ bulk_edges items (Z.to_nat (n-1))) -∗ upper_words ptr h -∗
    counts after roots ∗ upper_words ptr after.
  Proof.
    intros Hn Hx. rewrite /repeat_items.
    replace (Z.to_nat n) with (S (Z.to_nat (n-1))) by lia.
    exact (transfer_extend h roots x header items (copies (Z.to_nat (n-1)) items) Hx).
  Qed.
End Counts.
