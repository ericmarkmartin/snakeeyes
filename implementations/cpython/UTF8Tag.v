From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask.

Local Open Scope Z_scope.

(* An encoding tag leaves exactly the low bits of the word for
   the payload. The disjoint fields justify replacing OR by addition. *)
Lemma utf8_tag marker n bits :
  0 ≤ bits -> marker mod 2^bits = 0 -> 0 ≤ n < 2^bits ->
  Z.lor marker n = marker + n.
Proof.
  intros Hbits Htag Hn.
  have Hzero : Z.land marker n = 0.
  { rewrite (split_land _ _ bits) //. rewrite Htag (Z.div_small _ _ Hn).
    by rewrite Z.land_0_l Z.land_0_r Z.mul_0_r. }
  by rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor.
Qed.

Lemma utf8_continuation n : Z.lor 128 (Z.land n 63) = continuation n.
Proof.
  change 63 with (Z.ones 6). rewrite Z.land_ones; last done.
  rewrite (utf8_tag _ _ 6); try done. by apply Z.mod_pos_bound.
Qed.
