From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Representation.

Local Open Scope Z_scope.

Definition scan_bytes (bs : list byte) : val := (λ b, MByte b None) <$> bs.

Fixpoint octet_word (bs : list byte) : Z :=
  match bs with [] => 0 | b :: tail => 256 * octet_word tail + byte_val b end.

Fixpoint octet_mask (n : nat) : Z :=
  match n with O => 0 | S k => 256 * octet_mask k + 128 end.

Lemma byte_in_range (b : byte) : 0 ≤ byte_val b < 256.
Proof.
  have H : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
  have Hrange := val_to_Z_in_range _ _ _ H. change (0 ≤ byte_val b ≤ 255) in Hrange. lia.
Qed.

Lemma scan_bytes_value bs :
  val_to_Z_go (scan_bytes bs) = Some (octet_word bs).
Proof.
  induction bs as [|b bs IH]; first done.
  rewrite /scan_bytes fmap_cons /=. rewrite /scan_bytes in IH. by rewrite IH.
Qed.

Lemma load_octets bs :
  length bs = 8%nat -> val_to_Z (scan_bytes bs) u64 = Some (octet_word bs).
Proof.
  intros Hlen. rewrite /val_to_Z bool_decide_true.
  - by rewrite scan_bytes_value.
  - by rewrite /scan_bytes length_fmap Hlen.
Qed.

(* Split bitwise AND into a high word and n low bits. *)
Lemma split_land a b n :
  0 ≤ n ->
  Z.land a b = 2^n * Z.land (a / 2^n) (b / 2^n) +
    Z.land (a mod 2^n) (b mod 2^n).
Proof.
  intros Hn.
  have Hhi : Z.land a b / 2^n = Z.land (a / 2^n) (b / 2^n).
  { by rewrite -!Z.shiftr_div_pow2 // Z.shiftr_land. }
  have Hlo : Z.land a b mod 2^n = Z.land (a mod 2^n) (b mod 2^n).
  { rewrite -!Z.land_ones //. set m := Z.ones n.
    rewrite -(Z.land_assoc a m (Z.land b m)) (Z.land_comm b m) (Z.land_assoc m m b).
    by rewrite Z.land_diag (Z.land_comm m b) Z.land_assoc. }
  rewrite -Hhi -Hlo. apply Z.div_mod. by apply Z.pow_nonzero.
Qed.

Lemma byte_mask b :
  Z.land (byte_val b) 128 = if decide (byte_val b < 128) then 0 else 128.
Proof.
  have Hb := byte_in_range b.
  rewrite (split_land _ _ 7) //.
  change (2^7) with 128. change (128 / 128) with 1. change (128 mod 128) with 0.
  rewrite Z.land_0_r. destruct (decide (byte_val b < 128)).
  - by rewrite Z.div_small; last lia.
  - have Hq : byte_val b / 128 = 1.
    { symmetry. apply Z.div_unique with (byte_val b - 128); lia. }
    by rewrite Hq.
Qed.

Lemma word_mask b bs :
  Z.land (octet_word (b :: bs)) (octet_mask (length (b :: bs))) =
    256 * Z.land (octet_word bs) (octet_mask (length bs)) + Z.land (byte_val b) 128.
Proof.
  have Hb := byte_in_range b. cbn [octet_word octet_mask length].
  rewrite (split_land _ _ 8) //. change (2^8) with 256.
  have Hdiv (x y : Z) : 0 ≤ y < 256 -> (256 * x + y) / 256 = x.
  { intros Hy. symmetry. apply Z.div_unique with y; lia. }
  have Hmod (x y : Z) : 0 ≤ y < 256 -> (256 * x + y) mod 256 = y.
  { intros Hy. rewrite Z.mod_eq; last done. rewrite Hdiv; lia. }
  by rewrite !Hdiv // !Hmod //.
Qed.

Lemma masked_octets bs :
  Z.land (octet_word bs) (octet_mask (length bs)) = 0 ↔
  Forall (λ b, byte_val b < 128) bs.
Proof.
  induction bs as [|b bs IH].
  - split; [by constructor|done].
  - rewrite word_mask byte_mask Forall_cons -IH.
    have Hmask : 0 ≤ octet_mask (length bs).
    { clear. induction (length bs); cbn [octet_mask]; lia. }
    have Hnonneg : 0 ≤ Z.land (octet_word bs) (octet_mask (length bs)).
    { apply Z.land_nonneg. by right. }
    destruct (decide (byte_val b < 128)); lia.
Qed.

Theorem scan_mask bs :
  length bs = 8%nat ->
  Z.land (octet_word bs) 9259542123273814144 = 0 ↔
  Forall (λ b, byte_val b < 128) bs.
Proof.
  intros Hlen. rewrite -masked_octets Hlen. done.
Qed.
