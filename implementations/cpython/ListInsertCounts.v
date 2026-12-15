From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage.
From SnakeEyes.CPython Require Import Increment ReferenceCounts ReleaseCounts
  ListCounts ListReverseApi ListIns.

Local Open Scope Z_scope.

Lemma insert_permutation {A : Type} (xs : list A) j q :
  xs ++ [q] ≡ₚ insert_at xs j q.
Proof.
  rewrite /insert_at. set k := insertion_offset xs j.
  rewrite -{1}(take_drop k xs) -app_assoc. apply Permutation_app_head.
  symmetry. apply Permutation_cons_append.
Qed.

Section Counts.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Implicit Types (h : object_heap Id) (x y : Id) (header : sequence_header Id)
    (items : list Id) (roots : gmultiset Id).
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  Lemma insert_reference_live h roots y :
    live h y -> counts h roots -∗
    insert_reference (ptr y) (counts h roots) (counts h (roots ⊎ {[+ y +]})).
  Proof.
    iIntros (Hy) "Hcounts". iSplit.
    { iDestruct (expose_count _ _ _ _ _ Hy with "Hcounts") as (k _) "[[Hb _] _]".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iSplit; first done.
    iDestruct (expose_count _ _ _ _ _ Hy with "Hcounts") as (k _) "[Hcount Hclose]".
    iExists k. by iFrame.
  Qed.

  (* Insertion adds exactly the same edge as append. Moving that edge
     to the requested position requires no further physical count write. *)
  Lemma transfer_insert h roots x y header items j :
    object_at h x (list_record header items) ->
    let after := <[x := Some (list_record header (insert_at items j y))]> h in
    counts h (roots ⊎ {[+ y +]}) -∗ upper_words ptr h -∗
    counts after roots ∗ upper_words ptr after.
  Proof.
    iIntros (Hx after) "Hcounts Hupper".
    iDestruct (transfer_append _ _ _ _ _ _ _ _ Hx with "Hcounts Hupper") as "[Hcounts Hupper]".
    iPoseProof (transfer_reorder ptr outside _ roots x header _ _
      (lookup_insert_eq h x _) (insert_permutation items j y) with "Hcounts Hupper") as "Hafter".
    by iEval (rewrite insert_insert_eq) in "Hafter".
  Qed.
End Counts.
