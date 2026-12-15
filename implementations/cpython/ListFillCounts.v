From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ListCounts
  ListReverseApi ListSetWrite ListSetCounts.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x y : Id) (header : sequence_header Id)
    (slots : list (option Id)) (roots : gmultiset Id).

  Lemma occupied_app slots more :
    occupied (slots ++ more) = (occupied slots ++ occupied more)%list.
  Proof.
    induction slots as [|[x|] slots IH]; first done.
    all: simpl; by rewrite IH.
  Qed.

  Lemma private_list_record header slots :
    sequence_record header (PrivateSlots ListPayload slots) = list_record header (occupied slots).
  Proof. by rewrite /list_record /sequence_record /= occupied_full. Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* Project away the holes. A replacement acts on the number of
     occupied positions before i. Filling a hole adds an edge and then
     permutes it into place, preserving every physical count. *)
  Lemma transfer_fill h roots x y old header slots i :
    object_at h x (sequence_record header (PrivateSlots ListPayload slots)) ->
    at_index slots i = Some old -> y ∈ roots ->
    let written := replace_at slots i (Some y) in
    let after := <[x := Some (sequence_record header (PrivateSlots ListPayload written))]> h in
    counts h roots -∗ upper_words ptr h -∗ counts after (exchanged roots y old) ∗
      upper_words ptr after.
  Proof.
    intros Hx Hindex Hy written after.
    rewrite private_list_record in Hx.
    rewrite /after private_list_record /written /replace_at occupied_app.
    have Hlookup := at_index_lookup _ _ _ Hindex.
    rewrite -(take_drop_middle _ _ _ Hlookup) occupied_app in Hx.
    set pre := occupied (take (Z.to_nat i) slots).
    set rest := occupied (drop (S (Z.to_nat i)) slots).
    fold pre in Hx. destruct old as [z|]; cbn [occupied] in Hx |- *; fold rest in Hx |- *.
    - have Hhit : at_index (pre ++ z :: rest) (length pre) = Some z.
      { rewrite /at_index (proj2 (Z.ltb_ge _ _) (Nat2Z.is_nonneg _)).
        by rewrite Nat2Z.id nth_error_app2 // Nat.sub_diag. }
      have Hwritten : replace_at (pre ++ z :: rest) (length pre) y =
          (pre ++ y :: rest)%list.
      { rewrite /replace_at Nat2Z.id take_app_length.
        rewrite -Nat.add_1_r -drop_drop drop_app_length. done. }
      rewrite -Hwritten. by apply transfer_replace.
    - iIntros "Hcounts Hupper".
      have Hroots : roots = (roots ∖ {[+ y +]}) ⊎ {[+ y +]}.
      { rewrite comm_L. by apply gmultiset_disj_union_difference'. }
      iAssert (counts h ((roots ∖ {[+ y +]}) ⊎ {[+ y +]})) with "[Hcounts]" as "Hcounts".
      { by rewrite -Hroots. }
      iDestruct (transfer_append ptr outside _ _ _ y _ _ Hx with "Hcounts Hupper")
        as "[Hcounts Hupper]".
      have Happend : object_at (<[x := Some (list_record header ((pre ++ rest) ++ [y]))]> h)
        x (list_record header ((pre ++ rest) ++ [y])) by rewrite /object_at lookup_insert_eq.
      have Hperm : ((pre ++ rest) ++ [y]) ≡ₚ (pre ++ y :: rest).
      { rewrite -app_assoc. apply Permutation_app_head. symmetry. apply Permutation_cons_append. }
      iPoseProof (transfer_reorder ptr outside _ _ _ _ _ _ Happend Hperm
        with "Hcounts Hupper") as "Hafter".
      by iEval (rewrite insert_insert_eq) in "Hafter".
  Qed.
End Counts.
