From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeOrder.

Local Open Scope Z_scope.

(* Each cursor is a mathematical decomposition. The implementation
   indexes both original allocations using the same signed integer. *)
Definition uca_cursor {A : Type} (input suffix : list A) (i : Z) :=
  ∃ prefix, input = prefix ++ suffix ∧ Z.of_nat (length prefix) = i.

Definition uca_head {A : Type} (z : A) (xs : list A) :=
  match xs with [] => z | x :: _ => x end.

Lemma uca_first {A} (xs : list A) : uca_cursor xs xs 0.
Proof. by exists []. Qed.

Lemma uca_index {A} (xs ys : list A) i z :
  uca_cursor xs ys i -> (xs ++ [z]) !! Z.to_nat i = Some (uca_head z ys).
Proof.
  intros [us [-> <-]]. rewrite Nat2Z.id -app_assoc lookup_app_r; last done.
  rewrite Nat.sub_diag. by destruct ys.
Qed.

Lemma uca_advance {A} (xs ys : list A) x i :
  uca_cursor xs (x :: ys) i -> uca_cursor xs ys (i+1).
Proof.
  intros [us [-> <-]]. exists (us ++ [x]). rewrite -app_assoc length_app /=.
  split; first done. lia.
Qed.

Lemma uca_count s xs i :
  uca_cursor s xs i -> 0 ≤ i ∧ character_count s = i + character_count xs.
Proof. intros [us [-> <-]]. rewrite /character_count length_app. lia. Qed.

Definition uca_continue c d := bool_decide (c ≠ 0) && bool_decide (d ≠ 0).
Definition uca_left_longer (n i c : Z) := bool_decide (n ≠ i) || bool_decide (c ≠ 0).
Definition uca_stop n i c d :=
  if uca_left_longer n i c then 1 else if bool_decide (d ≠ 0) then -1 else 0.

Lemma uca_clean y ys : byte0 ∉ y :: ys -> byte_val y ≠ 0.
Proof.
  intros Hclean Hz. apply Hclean. rewrite elem_of_cons. left. apply byte_eq. by rewrite Hz.
Qed.

Lemma uca_exit s xs ys i :
  uca_cursor s xs i -> byte0 ∉ ys ->
  uca_continue (uca_head 0 xs) (byte_val (uca_head byte0 ys)) = false ->
  compare_wide_ascii xs (byte_val <$> ys) =
    uca_stop (character_count s) i (uca_head 0 xs) (byte_val (uca_head byte0 ys)).
Proof.
  intros Hxs Hclean Hexit. have [_ Hn] := uca_count _ _ _ Hxs.
  rewrite /uca_continue in Hexit. rewrite /uca_stop /uca_left_longer.
  destruct xs as [|x xs], ys as [|y ys].
  - change (character_count s = i + 0) in Hn. rewrite bool_decide_false; [done|lia].
  - change (character_count s = i + 0) in Hn. rewrite bool_decide_false; last lia.
    have Hy := uca_clean _ _ Hclean. by simpl; rewrite bool_decide_true.
  - rewrite /character_count length_cons in Hn.
    rewrite bool_decide_true; [done|rewrite /character_count; lia].
  - rewrite /character_count length_cons in Hn.
    rewrite bool_decide_true; last by rewrite /character_count; lia.
    have Hy := uca_clean _ _ Hclean.
    change (bool_decide (x ≠ 0) && bool_decide (byte_val y ≠ 0) = false) in Hexit.
    rewrite (bool_decide_true _ Hy) andb_true_r in Hexit.
    apply bool_decide_eq_false_1 in Hexit. by have -> : x = 0 by lia.
Qed.

Lemma uca_different x y xs ys :
  x ≠ 0 -> x ≠ y -> compare_wide_ascii (x :: xs) (y :: ys) = uo_score x y.
Proof.
  intros Hnz Hne. rewrite /= (proj2 (Z.eqb_neq x 0) Hnz) /uo_score.
  destruct (Z.ltb_spec x y); first by rewrite bool_decide_true.
  rewrite bool_decide_false; last lia. by rewrite (proj2 (Z.ltb_lt y x) ltac:(lia)).
Qed.

Lemma uca_same x xs ys :
  x ≠ 0 -> compare_wide_ascii (x :: xs) (x :: ys) = compare_wide_ascii xs ys.
Proof. intros Hx. by rewrite /= (proj2 (Z.eqb_neq x 0) Hx) Z.ltb_irrefl. Qed.
