From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer.

Local Open Scope Z_scope.

Definition digit_ok (d : Z) := 0 <= d < 2^30.
Definition digit_sign (tag : Z) := 1 - Z.land tag 3.
Definition digit_count (tag : Z) := tag ≫ 3.
Definition nonzero_sign (s : Z) := s = 1 \/ s = -1.

(* The list follows the order of the C loop, most significant first.
   The memory predicate below indexes it from the high end of ob_digit. *)
Fixpoint magnitude (x : Z) (digits : list Z) : Z :=
  match digits with
  | [] => x
  | d :: tail => magnitude (x * 2^30 + d) tail
  end.

Inductive long_encoding (tag : Z) : list Z -> Z -> Prop :=
| Compact d : tag < 16 -> digit_ok d -> -1 <= digit_sign tag <= 1 ->
    long_encoding tag [d] (digit_sign tag * d)
| Multiple ds : 16 <= tag -> digit_count tag = Z.of_nat (length ds) ->
    nonzero_sign (digit_sign tag) -> Forall digit_ok ds ->
    long_encoding tag ds (magnitude 0 ds * digit_sign tag).

Definition shifted_word (x : Z) := (x ≪ 30) mod int_modulus u64.
Definition append_digit (x d : Z) := Z.lor (shifted_word x) d.
Definition loses_bits (x d : Z) := bool_decide ((append_digit x d ≫ 30) <> x).

Lemma shifted_word_spec x :
  shifted_word x = (x mod 2^34) ≪ 30.
Proof.
  rewrite /shifted_word !Z.shiftl_mul_pow2; try done.
  change (int_modulus u64) with (2^34 * 2^30).
  by rewrite Z.mul_mod_distr_r.
Qed.

Lemma append_digit_spec x d :
  digit_ok d -> append_digit x d = x mod 2^34 * 2^30 + d.
Proof.
  intros [Hlo Hhi]. rewrite /append_digit shifted_word_spec.
  have Hmask : Z.land ((x mod 2^34) ≪ 30) d = 0.
  { apply Z.bits_inj. intros i. rewrite Z.land_spec Z.bits_0.
    destruct (decide (i < 30)) as [Hlt|Hge].
    - by rewrite Z.shiftl_spec_low.
    - rewrite (proj1 (Z.bounded_iff_bits_nonneg 30 d ltac:(done) Hlo) Hhi i ltac:(lia)).
      by rewrite andb_false_r. }
  rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor; try done.
  by rewrite Z.shiftl_mul_pow2.
Qed.

Lemma recover_upper_digits x d :
  digit_ok d -> append_digit x d ≫ 30 = x mod 2^34.
Proof.
  intros Hd. rewrite (append_digit_spec _ _ Hd) Z.shiftr_div_pow2; last done.
  rewrite Z.div_add_l; last done. rewrite (Z.div_small _ _ Hd). lia.
Qed.

Lemma append_digit_in_range x d :
  digit_ok d -> append_digit x d ∈ u64.
Proof.
  intros Hd. rewrite (append_digit_spec _ _ Hd).
  have Hmod := Z.mod_pos_bound x (2^34) ltac:(done).
  rewrite /digit_ok in Hd.
  change (0 <= x mod 2^34 * 2^30 + d <= 2^64 - 1). lia.
Qed.

Lemma append_digit_exact x d :
  digit_ok d -> loses_bits x d = false -> append_digit x d = x * 2^30 + d.
Proof.
  intros Hd. rewrite /loses_bits (recover_upper_digits _ _ Hd)
    bool_decide_eq_false (append_digit_spec _ _ Hd). intros H. lia.
Qed.

Lemma magnitude_lower_bound x ds :
  0 <= x -> Forall digit_ok ds -> x <= magnitude x ds.
Proof.
  intros Hx Hds. revert x Hx. induction Hds as [|d ds Hd Hds IH]; first done.
  intros x Hx. simpl. apply Z.le_trans with (x * 2^30 + d).
  - rewrite /digit_ok in Hd. lia.
  - apply IH. rewrite /digit_ok in Hd. lia.
Qed.

(* CPython tests whether shifting the new word back recovers its
   predecessor. If that test fails, the exact magnitude already exceeds
   every signed result, regardless of the remaining digits. *)
Lemma lost_bits_overflow x d ds s :
  x ∈ u64 -> digit_ok d -> Forall digit_ok ds -> nonzero_sign s ->
  loses_bits x d = true ->
  as_ssize (max_int ssize_t) (Some (magnitude x (d :: ds) * s)) = Raised SsizeOverflow.
Proof.
  intros Hx Hd Hds Hs.
  rewrite /loses_bits (recover_upper_digits _ _ Hd) bool_decide_eq_true.
  intros Hlost. change (0 <= x <= 2^64 - 1) in Hx.
  have Hhigh : 2^34 <= x.
  { destruct (decide (x < 2^34)); last lia. exfalso. apply Hlost. apply Z.mod_small. lia. }
  rewrite /digit_ok in Hd. simpl magnitude.
  have Hmag := magnitude_lower_bound (x * 2^30 + d) ds ltac:(lia) Hds.
  apply as_ssize_overflow. change (max_int ssize_t) with (2^63 - 1).
  destruct Hs as [->| ->]; lia.
Qed.

Lemma tag_mask_range tag : 0 <= Z.land tag 3 <= 3.
Proof.
  change (0 <= Z.land tag (Z.ones 2) <= 3). rewrite Z.land_ones; last done.
  have H := Z.mod_pos_bound tag (2^2) ltac:(done). lia.
Qed.

Lemma digit_count_range tag :
  tag ∈ u64 -> digit_count tag ∈ i64.
Proof.
  intros Htag. change (0 <= tag <= 2^64-1) in Htag.
  rewrite /digit_count Z.shiftr_div_pow2; last done.
  change (-(2^63) <= tag / 2^3 <= 2^63-1). lia.
Qed.

Lemma compact_range tag d :
  digit_ok d -> digit_sign tag * d ∈ i64.
Proof.
  intros [Hlo Hhi]. have Hmask := tag_mask_range tag.
  rewrite /digit_sign. change (-(2^63) <= (1 - Z.land tag 3) * d <= 2^63-1). nia.
Qed.

(* The pinned target narrows unsigned subtraction by interpreting
   the low bits as a two's-complement signed integer. Both specialized
   helpers first convert the low two bits, then subtract in range. *)
Definition signed_low bits n :=
  (n + 2^(bits - 1)) mod 2^bits - 2^(bits - 1).

Lemma digit_sign_native tag :
  let original := digit_sign tag mod int_modulus u64 in
  signed_low 32 original = digit_sign tag /\ signed_low 64 original = digit_sign tag.
Proof.
  have Hmask := tag_mask_range tag.
  have Hcases : Z.land tag 3 = 0 \/ Z.land tag 3 = 1 \/ Z.land tag 3 = 2 \/ Z.land tag 3 = 3 by lia.
  rewrite /digit_sign. destruct Hcases as [->|[->|[->| ->]]]; done.
Qed.

Lemma min_magnitude_native :
  (0 - (min_int i64 mod int_modulus u64)) mod int_modulus u64 = 2^63.
Proof. done. Qed.

Lemma negative_sign_cast_unavailable σ v it result :
  it = i32 \/ it = i64 -> val_to_Z v u64 = Some (max_int u64) ->
  ~ eval_un_op (CastOp (IntOp it)) (IntOp u64) σ v result.
Proof.
  intros Hit Hv. inversion 1; simplify_eq.
  revert select (val_of_Z _ _ _ = _).
  intros Hcast. apply val_of_Z_in_range in Hcast.
  destruct Hcast as [_ Hhi]. destruct Hit as [->| ->]; exact (Hhi eq_refl).
Qed.

Definition is_signed_min s x := bool_decide (s < 0) && bool_decide (x = 2^63).

Lemma small_signed_word s x :
  nonzero_sign s -> x ∈ u64 -> x <= max_int i64 -> x * s ∈ i64.
Proof.
  intros Hs Hx Hle. change (0 <= x <= 2^64 - 1) in Hx.
  change (x <= 2^63 - 1) in Hle.
  change (-(2^63) <= x * s <= 2^63 - 1). destruct Hs as [->| ->]; lia.
Qed.

(* Among magnitudes larger than PY_SSIZE_T_MAX, only 2^63 with
   negative sign has a signed representation. *)
Lemma large_signed_word s x :
  nonzero_sign s -> ~ (x <= max_int i64) ->
  if is_signed_min s x then x * s = min_int i64
  else as_ssize (max_int ssize_t) (Some (x * s)) = Raised SsizeOverflow.
Proof.
  intros Hs Hgt. change (~ (x <= 2^63 - 1)) in Hgt.
  destruct (is_signed_min s x) eqn:Hmin.
  - rewrite /is_signed_min andb_true_iff !bool_decide_eq_true in Hmin.
    change (x * s = -(2^63)). destruct Hs as [-> | ->]; lia.
  - apply as_ssize_overflow. change (max_int ssize_t) with (2^63 - 1).
    rewrite /is_signed_min in Hmin.
    destruct Hs as [->| ->]; first lia.
    change (bool_decide (x = 2^63) = false) in Hmin.
    rewrite bool_decide_eq_false in Hmin. lia.
Qed.
