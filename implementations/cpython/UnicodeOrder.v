From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import MemCompare.

Local Open Scope Z_scope.

Definition uo_common (s t : text) := Nat.min (length s) (length t).
Definition uo_score (x y : Z) := if bool_decide (x < y) then -1 else 1.
Definition uo_balance n m := if bool_decide (n = m) then 0 else uo_score n m.
Definition uo_break_tie prefix tie := if bool_decide (prefix = 0) then tie else prefix.

Lemma uo_count s t : Z.of_nat (uo_common s t) = Z.min (character_count s) (character_count t).
Proof. by rewrite /uo_common /character_count Nat2Z.inj_min. Qed.

Lemma uo_prefix_lengths s t :
  length (take (uo_common s t) s) = uo_common s t ∧
  length (take (uo_common s t) t) = uo_common s t.
Proof. rewrite !length_take /uo_common. lia. Qed.

Lemma uo_score_char x y s t : x ≠ y -> compare_text (x :: s) (y :: t) = uo_score x y.
Proof.
  intros Hne. rewrite /uo_score /=. destruct (Z.ltb_spec x y).
  - by rewrite bool_decide_true.
  - rewrite bool_decide_false; last lia. by rewrite (proj2 (Z.ltb_lt y x) ltac:(lia)).
Qed.

Lemma uo_same_char x s t : compare_text (x :: s) (x :: t) = compare_text s t.
Proof. by rewrite /= Z.ltb_irrefl. Qed.

Lemma uo_score_tie x y tie : uo_break_tie (uo_score x y) tie = uo_score x y.
Proof. rewrite /uo_break_tie /uo_score. by destruct (bool_decide (x < y)). Qed.

Lemma uo_balance_cons x y s t :
  uo_balance (character_count (x :: s)) (character_count (y :: t)) =
    uo_balance (character_count s) (character_count t).
Proof.
  rewrite /uo_balance /uo_score /character_count !length_cons !Nat2Z.inj_succ.
  by repeat case_bool_decide; try lia.
Qed.

(* The common prefix has equal lengths. Only an exact tie on all
   its units reaches the block comparing the original lengths. *)
Lemma uo_total s t :
  compare_text s t =
    uo_break_tie (compare_text (take (uo_common s t) s) (take (uo_common s t) t))
      (uo_balance (character_count s) (character_count t)).
Proof.
  induction s as [|x s IH] in t |- *; destruct t as [|y t]; first done.
  - change (-1 = uo_balance 0 (Z.of_nat (S (length t)))).
    rewrite /uo_balance /uo_score. by repeat case_bool_decide; try lia.
  - change (1 = uo_balance (Z.of_nat (S (length s))) 0).
    rewrite /uo_balance /uo_score. by repeat case_bool_decide; try lia.
  - have -> : uo_common (x :: s) (y :: t) = S (uo_common s t) by done.
    cbn [take firstn]. rewrite uo_balance_cons.
    destruct (decide (x = y)) as [->|Hne].
    + by rewrite !uo_same_char IH.
    + by rewrite !uo_score_char // uo_score_tie.
Qed.

Lemma uo_sign s t : Z.sgn (compare_text s t) = compare_text s t.
Proof.
  induction s as [|x s IH] in t |- *; destruct t as [|y t]; try done.
  destruct (decide (x = y)) as [->|Hne]; first by rewrite uo_same_char IH.
  rewrite uo_score_char // /uo_score. by destruct (bool_decide (x < y)).
Qed.
