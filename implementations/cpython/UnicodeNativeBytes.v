From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare UnicodeUnit UCS4Input UCS4Widen
  UnicodeClass UnicodeJoinText.

Local Open Scope Z_scope.

Lemma native_octets z n : ∃ bs, val_of_Z_go z n None = scan_bytes bs.
Proof.
  induction n as [|n IH] in z |- *; first by exists [].
  destruct (IH (z / byte_modulus)) as [bs Hbs].
  simpl. rewrite Hbs. by eexists (_ :: bs).
Qed.

Lemma native_serialized width s :
  Forall (λ c, c ∈ unit_type width) s -> ∃ bs, native_units width s = scan_bytes bs.
Proof.
  intros Hfit. induction Hfit as [|c s Hc Hs [bs Hbs]]; first by exists [].
  change (∃ us, i2v c (unit_type width) ++ native_units width s = scan_bytes us).
  rewrite Hbs /i2v /val_of_Z (bool_decide_true _ Hc).
  destruct (native_octets
    (if bool_decide (c < 0) then c + int_modulus (unit_type width) else c)
    (bytes_per_int (unit_type width))) as [cs Hcs].
  exists (cs ++ bs). by rewrite Hcs /scan_bytes fmap_app.
Qed.

Lemma native_injective width s t :
  Forall (λ c, c ∈ unit_type width) s -> Forall (λ c, c ∈ unit_type width) t ->
  length s = length t -> native_units width s = native_units width t -> s = t.
Proof.
  intros Hs. induction Hs as [|a s Ha Hs IH] in t |- *; destruct t as [|b t];
    intros Ht Hn; [done|discriminate|discriminate|].
  inversion Ht as [|? ? Hb Hrest]; subst.
  change (i2v a (unit_type width) ++ native_units width s =
    i2v b (unit_type width) ++ native_units width t -> a :: s = b :: t). intros Heq.
  have Hword := f_equal (take (bytes_per_int (unit_type width))) Heq.
  have Hsame : i2v a (unit_type width) = i2v b (unit_type width).
  { by rewrite !take_app_length' in Hword; try rewrite i2v_length. }
  have Hval := val_to_of_Z _ _ _ _ (unit_encoded _ _ Ha).
  rewrite Hsame (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hb)) in Hval.
  injection Hval as <-. f_equal. apply IH; [done|by injection Hn|].
  by apply app_inv_head in Heq.
Qed.

(* CPython asks memcmp for equality only. For multi-byte characters
   native byte order need not agree with code point order. *)
Lemma native_equality c d s t xs ys z :
  uj_fits c s -> uj_fits d t -> class_kind c = class_kind d -> length s = length t ->
  uj_units c s = scan_bytes xs -> uj_units d t = scan_bytes ys ->
  Z.sgn z = byte_order xs ys -> bool_to_Z (bool_decide (0 = z)) = same_text s t.
Proof.
  intros Hs Ht Hk Hn Hx Hy Hz.
  have Hwidth : class_width c = class_width d by destruct c, d.
  have Hzero : 0 = z ↔ s = t.
  { rewrite eq_comm -Z.sgn_null_iff Hz bytes_equal -Hx -Hy /uj_units Hwidth.
    split; last by intros ->. apply native_injective; [rewrite -Hwidth| |done]; by apply uj_representable. }
  rewrite /same_text. destruct list_eq_dec as [H|H].
  - by rewrite (bool_decide_true _ (proj2 Hzero H)).
  - rewrite bool_decide_false; first done. by intros Hbad; apply H, Hzero.
Qed.
