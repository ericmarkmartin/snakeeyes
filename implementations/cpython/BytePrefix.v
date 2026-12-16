From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask.

Local Open Scope Z_scope.

(* The prefix excludes the first NUL. The logical input still includes
   every byte up to its explicit length. *)
Fixpoint byte_prefix (bs : list byte) : list byte :=
  match bs with
  | [] => []
  | b :: rest => if decide (byte_val b = 0) then [] else b :: byte_prefix rest
  end.

Definition bytes_nul (bs : list byte) := existsb (Z.eqb 0) (byte_val <$> bs).

Lemma byte_prefix_terminated bs :
  ∃ suffix, bs ++ [byte0] = (byte_prefix bs ++ [byte0]) ++ suffix.
Proof.
  induction bs as [|b bs [suffix Hsuffix]].
  - by exists [].
  - simpl. case_decide as Hb.
    + have -> : b = byte0 by apply byte_eq.
      by exists (bs ++ [byte0]).
    + exists suffix. simpl. by f_equal.
Qed.

Lemma byte_prefix_clean bs : byte0 ∉ byte_prefix bs.
Proof.
  induction bs as [|b bs IH]; first by apply not_elem_of_nil.
  simpl. case_decide as Hb; first by apply not_elem_of_nil.
  rewrite elem_of_cons. intros [Heq|H]; last by apply IH. subst b. by apply Hb.
Qed.

Lemma byte_prefix_bound bs :
  (length (byte_prefix bs) ≤ length bs)%nat.
Proof.
  induction bs as [|b bs IH]; first done.
  simpl. case_decide; simpl; lia.
Qed.

Lemma bytes_nul_length bs :
  bool_decide (Z.of_nat (length (byte_prefix bs)) ≠ Z.of_nat (length bs)) = bytes_nul bs.
Proof.
  induction bs as [|b bs IH]; first done.
  change (bool_decide (Z.of_nat (length
      (if decide (byte_val b = 0) then [] else b :: byte_prefix bs)) ≠
      Z.of_nat (S (length bs))) = ((0 =? byte_val b) || bytes_nul bs)%bool).
  destruct (decide (byte_val b = 0)) as [Hb|Hb].
  - by rewrite Hb /=.
  - rewrite (proj2 (Z.eqb_neq 0 (byte_val b)) ltac:(congruence)) Bool.orb_false_l.
    rewrite -IH. apply bool_decide_ext. rewrite length_cons. lia.
Qed.

Lemma bytes_octets_count bs :
  character_count (byte_val <$> bs) = Z.of_nat (length bs).
Proof. by rewrite /character_count length_fmap. Qed.
