From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Slices.
From SnakeEyes.CAPI Require Import PointerArray.
From SnakeEyes.CPython Require Import TupleArrayFrame TupleSliceBounds TupleSliceCopy.

Local Open Scope Z_scope.

(* CPython leaves an overlarge low endpoint intact and raises the high
   endpoint to it. Both normalizations therefore select zero elements. *)
Lemma cut_length {O} (xs : list O) i j :
  cut_upper (length xs) i j - cut_lower i = Z.of_nat (length (segment xs i j)).
Proof.
  rewrite /segment length_take length_drop /high /low /cut_upper /cut_lower.
  lia.
Qed.

Lemma cut_subsequence {O} (xs : list O) i j :
  segment xs i j ⊆ xs.
Proof.
  intros y Hy. apply elem_of_take in Hy as (k & Hy & Hk).
  apply list_elem_of_lookup. rewrite lookup_drop in Hy. by eexists.
Qed.

Section Segment.
  Context `{!refinedcG Σ} {O : Type}.
  Variable ptr : O -> loc.

  Lemma cut_subarray p q xs i j :
    pointer_array (tuple_start p) q (ptr <$> xs) -∗
    pointer_array (cut_source p (cut_lower i)) q (ptr <$> segment xs i j) ∗
    (pointer_array (cut_source p (cut_lower i)) q (ptr <$> segment xs i j) -∗
       pointer_array (tuple_start p) q (ptr <$> xs)).
  Proof.
    destruct (decide (length xs < cut_lower i)) as [Hover|Hwithin].
    - have Hempty : segment xs i j = [].
      { apply nil_length_inv. have Hlen := cut_length xs i j. rewrite /cut_upper in Hlen. lia. }
      rewrite Hempty /=. iIntros "Hxs". iSplit; first done. iIntros "_". by iFrame.
    - set k := low xs i. set m := (high xs i j - k)%nat.
      have Hk : (k ≤ length xs)%nat by rewrite /k /low; lia.
      have Heq : Z.of_nat k = cut_lower i
        by rewrite /cut_lower in Hwithin; rewrite /k /low /cut_lower; lia.
      have Hsplit : xs = take k xs ++ segment xs i j ++ drop m (drop k xs).
      { change (xs = take k xs ++ take m (drop k xs) ++ drop m (drop k xs)).
        by rewrite !take_drop. }
      have Harr : pointer_array (tuple_start p) q (ptr <$> xs) ⊣⊢
        pointer_array (tuple_start p) q (ptr <$> take k xs) ∗
        pointer_array (cut_source p (cut_lower i)) q (ptr <$> segment xs i j) ∗
        pointer_array (cut_source p (cut_lower i) offset{void*}ₗ length (segment xs i j))
          q (ptr <$> drop m (drop k xs)).
      { rewrite {1}Hsplit !fmap_app !pointer_array_app !length_fmap length_take Nat.min_l //
          Heq /cut_source //. }
      rewrite Harr. iIntros "(Hl & $ & Hr) H". by iFrame.
  Qed.
End Segment.
