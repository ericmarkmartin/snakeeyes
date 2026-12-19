From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ListCounts.

Section Context.
  Context `{Countable Id}.
  Variable site : context_site Id.
  Local Notation src := (owner site).
  Local Notation graph := (ContextEdge.heap site).

  (* Exactly one extra edge is present when the context is non-null.
     The baseline may contain other references to the same object. *)
  Lemma context_incoming value :
    graph_incoming (graph value) = register (graph_incoming (graph None)) value.
  Proof.
    destruct value as [x|]; last done.
    rewrite (incoming_existing _ _ _ (present site (Some x)))
      (incoming_existing _ _ _ (present site None)) /ContextEdge.heap /object_heap
      !delete_insert_eq /record_edges /register /=.
    rewrite !list_to_set_disj_app /=.
    apply gmultiset_eq. intros y. rewrite list_to_set_disj_app !multiplicity_disj_union. lia.
  Qed.

  Lemma context_transfer old new rs :
    graph_incoming (graph old) ⊎ register rs new =
    graph_incoming (graph new) ⊎ register rs old.
  Proof.
    rewrite (context_incoming old) (context_incoming new). destruct old,new; rewrite /register; multiset_solver.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation low := (physical_counts ptr (λ _, outside)).

  (* The C store changes no counter. Transfer ownership of new into
     the slot and old to the temporary. Multiplicities balance even
     for a self-cycle, aliases with pending errors and old = new. *)
  Lemma exchange_counts old new rs :
    low (graph old) (register rs new) -∗ upper_words ptr (graph old) -∗
    low (graph new) (register rs old) ∗ upper_words ptr (graph new).
  Proof.
    have Heq : ∀ y d, count_cell ptr (λ _, outside) (graph old) (register rs new) y d =
      count_cell ptr (λ _, outside) (graph new) (register rs old) y d.
    { intros y [d|]; last done.
      have Ht := f_equal (multiplicity y) (context_transfer old new rs).
      rewrite !multiplicity_disj_union in Ht.
      by rewrite /count_cell /external_count -!Nat.add_assoc Ht. }
    rewrite /physical_counts /upper_words.
    rewrite (big_sepM_delete _ (graph old) src _ (present site old))
      (big_sepM_delete (upper_cell ptr) (graph old) src _ (present site old))
      (big_sepM_delete _ (graph new) src _ (present site new))
      (big_sepM_delete (upper_cell ptr) (graph new) src _ (present site new)).
    have Hrest : delete src (graph old) = delete src (graph new)
      by rewrite /ContextEdge.heap /object_heap !delete_insert_eq.
    rewrite Hrest. iIntros "[Hcell Hrest] [Htop Hothers]".
    iSplitL "Hcell Hrest"; last by iFrame. iSplitL "Hcell"; first by rewrite Heq.
    iApply (big_sepM_mono with "Hrest"). intros y d Hy. by rewrite Heq.
  Qed.
End Context.
