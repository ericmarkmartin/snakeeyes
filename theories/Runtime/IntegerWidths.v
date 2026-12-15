From Stdlib Require Import ZArith Lia Bool.
Local Open Scope Z_scope.

(* LP64 field ranges shared by member access and argument conversions. *)
Definition long_max := 2 ^ 63 - 1.
Definition ulong_max := 2 ^ 64 - 1.
Definition low (signed : bool) bits := if signed then - (2 ^ (bits - 1)) else 0.
Definition high signed bits := low signed bits + 2 ^ bits - 1.
Definition in_field signed bits n := low signed bits <= n <= high signed bits.
Definition truncate signed bits n :=
  low signed bits + (n - low signed bits) mod (2 ^ bits).
Definition fits signed bits n :=
  (low signed bits <=? n) && (n <=? high signed bits).

Lemma truncate_fits signed bits n :
  0 < bits -> in_field signed bits (truncate signed bits n).
Proof.
  intros Hb. unfold truncate, in_field, high.
  pose proof (Z.mod_pos_bound (n - low signed bits) (2^bits)
    (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia))). lia.
Qed.

Lemma fits_exact signed bits n :
  fits signed bits n = true -> truncate signed bits n = n.
Proof.
  unfold fits, truncate, high. rewrite andb_true_iff, !Z.leb_le.
  intros [Hlo Hhi]. rewrite Z.mod_small; lia.
Qed.

Lemma char_truncation :
  fits true 8 255 = false /\ truncate true 8 255 = -1 /\
  fits false 8 (-1) = false /\ truncate false 8 (-1) = 255.
Proof. repeat split; reflexivity. Qed.
