From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextEdge CacheProgram RootDrain TupleRelease.
From SnakeEyes.Iris Require Import CountedGraph.
From SnakeEyes.CPython Require Import ExactCounts LeafCounts TupleReleaseCounts ExceptionContextCounts.

Section Transfer.
  Context `{Countable Id, !refinedcG Σ}.
  Variable outside : Id -> nat.
  Variable fixed : Id -> bool.
  Variable ptr : Id -> loc.
  Local Notation cells := (exact_cell outside fixed ptr).
  Local Notation counts := (exact_counts outside fixed ptr).
  Local Notation others := (exact_others outside fixed ptr).
  Local Notation value := (exact_value outside fixed).

  Lemma exact_exchange site old new rs :
    let graph := heap site in
    counts (graph old) (register rs new) -∗ counts (graph new) (register rs old).
  Proof.
    intros graph. set src := owner site.
    have Heq : ∀ y, value (graph old) (register rs new) y =
        value (graph new) (register rs old) y.
    { intros y. have Ht := f_equal (multiplicity y) (context_transfer site old new rs).
      rewrite !multiplicity_disj_union in Ht.
      by rewrite /exact_value /represented_refs /ReferenceCounts.external_count
        -!Nat.add_assoc /graph Ht. }
    rewrite /exact_counts (big_sepM_delete _ (graph old) src _ (present site old))
      (big_sepM_delete _ (graph new) src _ (present site new)).
    have Hrest : delete src (graph old) = delete src (graph new)
      by rewrite /graph /src /heap /object_heap !delete_insert_eq.
    rewrite Hrest. iIntros "[Hcell Hrest]".
    iSplitL "Hcell"; first by rewrite /exact_cell Heq.
    iApply (big_sepM_mono with "Hrest"). intros y [d|] Hy; last done.
    by rewrite /exact_cell Heq.
  Qed.

  (* The tuple's class is static, so deleting this single logical
     class edge preserves every exact word, including the class word. *)
  Lemma exact_retire h rs x cls after :
    fixed cls = true -> static_balance h rs x cls after ->
    others h rs x -∗ counts (<[x := None]> h) after.
  Proof.
    intros Hfixed Hbalance.
    rewrite /exact_counts big_sepM_insert_delete. iIntros "Hothers".
    iSplit; first done. iApply (big_sepM_mono with "Hothers"). intros y [d|] Hy; last done.
    rewrite /exact_cell /exact_value /represented_refs.
    destruct (decide (cls = y)) as [<-|Hne]; first by rewrite Hfixed.
    by rewrite (static_total outside _ _ _ _ _ _ Hbalance Hne).
  Qed.

  Theorem exact_retire_tuple h rs err x d xs :
    plain h x d xs -> fixed (class_id d) = true ->
    others h (with_indicator rs err) x -∗
    counts (<[x := None]> h) (with_indicator (pinned rs (rev xs)) err).
  Proof.
    intros Hplain Hfixed. apply (exact_retire _ _ _ _ _ Hfixed). by apply static_tuple.
  Qed.
End Transfer.
