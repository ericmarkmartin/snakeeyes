From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Number HashInteger.
From SnakeEyes.CPython Require Import LongValue.

Local Open Scope Z_scope.

Definition hash_modulus : Z := 2^61 - 1.
Definition residue (x : Z) := x mod hash_modulus.
Definition rotate_hash (x : Z) := Z.lor (Z.land (shifted_word x) hash_modulus) (x ≫ 31).
Definition reduce_hash (x : Z) := if bool_decide (x >= hash_modulus) then x - hash_modulus else x.
Definition hash_digit x d := reduce_hash (rotate_hash x + d).

Lemma residue_range x : 0 <= residue x < hash_modulus.
Proof. apply Z.mod_pos_bound. done. Qed.

(* The low 61 bits survive the 64-bit wrap of the left shift. They
   contain exactly the low 31 input bits shifted up by 30 places. *)
Lemma rotate_mask x :
  Z.land (shifted_word x) hash_modulus = shifted_word (x mod 2^31).
Proof.
  change hash_modulus with (Z.ones 61).
  rewrite Z.land_ones; last done. rewrite /shifted_word !Z.shiftl_mul_pow2; try done.
  rewrite Z.mod_mod_divide; last by exists 8.
  change (2^61) with (2^31 * 2^30). rewrite Z.mul_mod_distr_r; try done.
  symmetry. apply Z.mod_small.
  have Hlow := Z.mod_pos_bound x (2^31) ltac:(done).
  change (0 <= x mod 2^31 * 2^30 < 2^64). lia.
Qed.

Lemma upper_digit_ok x :
  0 <= x < hash_modulus -> digit_ok (x / 2^31).
Proof.
  rewrite /hash_modulus /digit_ok. intros [Hlo Hhi]. split.
  - by apply Z.div_pos.
  - apply Z.div_lt_upper_bound; [done|lia].
Qed.

Lemma rotate_hash_parts x :
  0 <= x < hash_modulus ->
  rotate_hash x = x mod 2^31 * 2^30 + x / 2^31.
Proof.
  intros Hx. rewrite /rotate_hash rotate_mask Z.shiftr_div_pow2; last done.
  fold (append_digit (x mod 2^31) (x / 2^31)).
  rewrite (append_digit_spec _ _ (upper_digit_ok _ Hx)).
  have Hlow := Z.mod_pos_bound x (2^31) ltac:(done).
  by rewrite (Z.mod_small (x mod 2^31)); last lia.
Qed.

Lemma rotate_hash_spec x :
  0 <= x < hash_modulus ->
  0 <= rotate_hash x < hash_modulus /\
  x * 2^30 = hash_modulus * (x / 2^31) + rotate_hash x.
Proof.
  intros Hx. rewrite (rotate_hash_parts _ Hx).
  have Hlow := Z.mod_pos_bound x (2^31) ltac:(done).
  have Hhigh := upper_digit_ok _ Hx.
  have Hparts := Z.div_mod x (2^31) ltac:(done).
  rewrite /digit_ok in Hhigh. rewrite /hash_modulus in Hx *.
  split; last lia. split; first lia.
  destruct (decide (x / 2^31 < 2^30 - 1)); lia.
Qed.

Lemma hash_sum_range x d :
  0 <= x < hash_modulus -> digit_ok d ->
  0 <= rotate_hash x + d < 2 * hash_modulus /\ rotate_hash x + d ∈ u64.
Proof.
  intros Hx Hd. have [Hrot _] := rotate_hash_spec _ Hx.
  rewrite /digit_ok in Hd. rewrite /hash_modulus in Hrot *.
  split; first lia. change (0 <= rotate_hash x + d <= 2^64 - 1). lia.
Qed.

Lemma hash_digit_spec x d :
  0 <= x < hash_modulus -> digit_ok d ->
  hash_digit x d = residue (x * 2^30 + d).
Proof.
  intros Hx Hd. have [_ Heq] := rotate_hash_spec _ Hx.
  have [Hsum _] := hash_sum_range _ _ Hx Hd.
  rewrite /hash_digit /reduce_hash /residue.
  case_bool_decide.
  - apply Z.mod_unique with (x / 2^31 + 1); unfold hash_modulus in *; lia.
  - apply Z.mod_unique with (x / 2^31); unfold hash_modulus in *; lia.
Qed.

Lemma residue_append x y d :
  residue x = residue y -> residue (x * 2^30 + d) = residue (y * 2^30 + d).
Proof.
  unfold residue. intros Hxy.
  have HM : hash_modulus ≠ 0 by done.
  rewrite (Z.add_mod (x * 2^30) d _ HM) (Z.add_mod (y * 2^30) d _ HM).
  by rewrite (Z.mul_mod x _ _ HM) (Z.mul_mod y _ _ HM) Hxy.
Qed.

(* The loop tracks an unbounded exact prefix x in the proof. Only
   the residue of x is required in the machine's accumulator. *)
Lemma hash_digit_step x d :
  digit_ok d -> hash_digit (residue x) d = residue (x * 2^30 + d).
Proof.
  intros Hd. rewrite (hash_digit_spec _ _ (residue_range _) Hd).
  apply residue_append. apply Z.mod_small. apply residue_range.
Qed.

Lemma signed_long_residue ds s :
  Forall digit_ok ds -> nonzero_sign s ->
  signed_residue domain64 (magnitude 0 ds * s) = residue (magnitude 0 ds) * s.
Proof.
  intros Hdigits Hsign.
  have Hm := magnitude_lower_bound 0 ds ltac:(done) Hdigits.
  set n := magnitude 0 ds in Hm *. unfold signed_residue, residue.
  change (modulus domain64) with hash_modulus.
  destruct Hsign as [->| ->].
  - by rewrite !Z.mul_1_r (Z.abs_eq n Hm) (proj2 (Z.ltb_ge _ _) Hm).
  - change (-1) with (- (1)). rewrite !Z.mul_opp_r !Z.mul_1_r Z.abs_opp (Z.abs_eq n Hm).
    destruct (decide (n = 0)) as [->|Hnz]; first done.
    by rewrite (proj2 (Z.ltb_lt (- n) 0) ltac:(lia)).
Qed.

Lemma compact_long_hash tag d :
  digit_ok d -> -1 <= digit_sign tag <= 1 ->
  hash_Z (integer_hash domain64 (digit_sign tag * d)) = reserve_error (digit_sign tag * d).
Proof.
  intros Hd Hs. apply small_integer_hash.
  change (modulus domain64) with (2^61 - 1). unfold digit_ok in Hd. nia.
Qed.

Lemma multiple_long_hash ds s :
  Forall digit_ok ds -> nonzero_sign s ->
  hash_Z (integer_hash domain64 (magnitude 0 ds * s)) =
    reserve_error (residue (magnitude 0 ds) * s).
Proof.
  intros Hd Hs. change (reserve_error (signed_residue domain64 (magnitude 0 ds * s)) =
    reserve_error (residue (magnitude 0 ds) * s)).
  by rewrite signed_long_residue.
Qed.
