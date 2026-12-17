From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeMaximum
  UnicodeJoinText UCS4Widen UnicodeScanClass.

Local Open Scope Z_scope.

Lemma us_lor_fit x y k :
  0 ≤ k -> 0 ≤ x < 2^k -> 0 ≤ y < 2^k -> 0 ≤ Z.lor x y < 2^k.
Proof.
  intros Hk Hx Hy. have Hz : Z.lor x y mod 2^k = Z.lor x y.
  { rewrite -Z.land_ones // Z.land_lor_distr_l !Z.land_ones //.
    by rewrite (Z.mod_small x) // (Z.mod_small y). }
  rewrite -{1 2}Hz. apply Z.mod_pos_bound. lia.
Qed.

Lemma us_unit_or w x y :
  x ∈ unit_type (us_width w) -> y ∈ unit_type (us_width w) ->
  Z.lor x y ∈ unit_type (us_width w).
Proof.
  destruct w.
  - change (0 ≤ x ≤ 65535 -> 0 ≤ y ≤ 65535 -> 0 ≤ Z.lor x y ≤ 65535).
    intros Hx Hy. have := us_lor_fit x y 16 ltac:(lia) ltac:(lia) ltac:(lia). lia.
  - change (0 ≤ x ≤ 2^32-1 -> 0 ≤ y ≤ 2^32-1 -> 0 ≤ Z.lor x y ≤ 2^32-1).
    intros Hx Hy. have := us_lor_fit x y 32 ltac:(lia) ltac:(lia) ltac:(lia). lia.
Qed.

Fixpoint us_bits (s : text) : Z :=
  match s with [] => 0 | x :: xs => Z.lor x (us_bits xs) end.

Lemma us_bits_one x : us_bits [x] = x.
Proof. apply Z.lor_0_r. Qed.

Lemma us_bits_four a b c d :
  us_bits [a; b; c; d] = Z.lor (Z.lor (Z.lor a b) c) d.
Proof. by rewrite /us_bits Z.lor_0_r !Z.lor_assoc. Qed.

Lemma us_bits_fit w s :
  Forall (λ a, a ∈ unit_type (us_width w)) s -> us_bits s ∈ unit_type (us_width w).
Proof.
  induction 1 as [|x s Hx Hs IH]; first by destruct w.
  by apply us_unit_or.
Qed.

Definition us_low c :=
  match c with CompactASCII => 7 | CompactLatin => 8 | _ => 16 end.

Lemma us_masked c n :
  n ∈ u32 -> Z.land n (us_mask c) = n - n mod 2^(us_low c).
Proof.
  intros Hn. change (0 ≤ n ≤ 2^32 - 1) in Hn.
  have -> : us_mask c = Z.land (Z.ones 32) (Z.lnot (Z.ones (us_low c))) by destruct c.
  rewrite Z.land_assoc Z.land_ones; last done. rewrite Z.mod_small; last lia.
  rewrite -Z.sub_land_same_l Z.land_ones; [done|by destruct c].
Qed.

Lemma us_mask_fits c n :
  n ∈ u32 -> Z.land n (us_mask c) ∈ u32.
Proof.
  intros Hn. rewrite us_masked; last done.
  change (0 ≤ n ≤ 2^32-1) in Hn. change (0 ≤ n - n mod 2^us_low c ≤ 2^32-1).
  have Hpos : 0 < 2^us_low c by destruct c.
  have := Z.mod_pos_bound n _ Hpos. have := Z.mod_le n _ (proj1 Hn) Hpos. lia.
Qed.

(* A mask tests all bits above the current class. The disjunction
   of four unsigned inputs fits exactly when all four inputs fit. *)
Lemma us_mask_pass c n :
  c ≠ CompactWide -> n ∈ u32 ->
  (Z.land n (us_mask c) = 0 ↔ 0 ≤ n ≤ class_limit c).
Proof.
  intros Hc Hn. rewrite us_masked; last done.
  change (0 ≤ n ≤ 2^32-1) in Hn.
  have Hpos : 0 < 2^us_low c by destruct c.
  have Hlim : class_limit c = 2^us_low c - 1 by destruct c.
  rewrite Hlim. split.
  - have := Z.mod_pos_bound n _ Hpos. lia.
  - intros H. rewrite Z.mod_small; lia.
Qed.

Lemma us_group_pass width c s :
  c ≠ CompactWide -> Forall (λ x, x ∈ unit_type width) s ->
  (Z.land (us_bits s) (us_mask c) = 0 ↔ uj_fits c s).
Proof.
  intros Hc. induction 1 as [|x s Hx Hs IH].
  - split; [constructor|done].
  - cbn [us_bits]. rewrite Z.land_lor_distr_l Z.lor_eq_0_iff IH
      (us_mask_pass c x Hc (unit_widens _ _ Hx)). by rewrite /uj_fits Forall_cons.
Qed.
