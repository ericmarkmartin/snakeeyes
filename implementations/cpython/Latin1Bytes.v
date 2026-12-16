From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs.
From SnakeEyes.CPython Require Import ASCIIMask.

Local Open Scope Z_scope.

(* The compact one-byte representation holds Latin-1 code points.
   The returned bytes below are UTF-8, with no trailing terminator. *)
Program Definition latin_lead (b : byte) : byte :=
  {| byte_val := 192 + byte_val b / 64 |}.
Next Obligation. intros b. have := byte_in_range b. change (byte_modulus) with 256. lia. Qed.

Program Definition latin_tail (b : byte) : byte :=
  {| byte_val := continuation (byte_val b) |}.
Next Obligation. intros b. rewrite /continuation. change (byte_modulus) with 256. lia. Qed.

Definition latin_char b :=
  if bool_decide (byte_val b < 128) then [b] else [latin_lead b; latin_tail b].

Definition latin_utf8 (data : list byte) := flat_map latin_char data.

Lemma latin_tag marker n :
  marker mod 64 = 0 -> 0 ≤ n < 64 -> Z.lor marker n = marker + n.
Proof.
  intros Htag Hn.
  have Hzero : Z.land marker n = 0.
  { rewrite (split_land _ _ 6) //. change (2 ^ 6) with 64.
    by rewrite Htag (Z.div_small n 64 Hn) Z.land_0_l Z.land_0_r. }
  by rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor.
Qed.

Lemma latin_lead_bits b :
  Z.lor 192 (byte_val b ≫ 6) = byte_val (latin_lead b).
Proof.
  rewrite Z.shiftr_div_pow2; last done. rewrite latin_tag; try done.
  change (2 ^ 6) with 64. have := byte_in_range b. lia.
Qed.

Lemma latin_tail_bits b :
  Z.lor 128 (Z.land (byte_val b) 63) = byte_val (latin_tail b).
Proof.
  change 63 with (Z.ones 6). rewrite Z.land_ones; last done.
  rewrite latin_tag; try done. by apply Z.mod_pos_bound.
Qed.

Lemma latin_char_utf8 b : byte_val <$> latin_char b = utf8_char (byte_val b).
Proof.
  rewrite /latin_char /utf8_char. have Hb := byte_in_range b.
  destruct (byte_val b <? 128)%Z eqn:Hlt.
  - apply Z.ltb_lt in Hlt. by rewrite bool_decide_true.
  - apply Z.ltb_ge in Hlt. rewrite bool_decide_false; last lia.
    have -> : (byte_val b <? 2048)%Z = true by apply Z.ltb_lt; lia. done.
Qed.

Lemma latin_length data : (length (latin_utf8 data) ≤ 2 * length data)%nat.
Proof.
  induction data as [|b data IH]; first done.
  change (length (latin_char b ++ latin_utf8 data) ≤ 2 * S (length data))%nat.
  rewrite length_app /latin_char. case_bool_decide; rewrite !length_cons length_nil; lia.
Qed.

Lemma latin_valid data : valid_text (byte_val <$> data).
Proof.
  apply Forall_fmap, Forall_forall. intros b _. have Hb := byte_in_range b.
  change (0 ≤ byte_val b ≤ 1114111). lia.
Qed.

Lemma latin_plain data : existsb surrogate (byte_val <$> data) = false.
Proof.
  induction data as [|b data IH]; first done.
  have Hb := byte_in_range b. have Hlow : (55296 <=? byte_val b)%Z = false by apply Z.leb_gt; lia.
  rewrite fmap_cons /= IH /surrogate Hlow. done.
Qed.

Theorem latin_encoding data :
  encoding_matches UTF8 (byte_val <$> data) (byte_val <$> latin_utf8 data).
Proof.
  split; first by apply latin_plain. induction data as [|b data IH]; first done.
  rewrite /latin_utf8 /= fmap_app latin_char_utf8. by rewrite /latin_utf8 in IH; rewrite IH.
Qed.
