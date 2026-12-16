From Stdlib Require Import List ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Text AsciiConversion LongLiteral LongInput.
Require SnakeEyes.Runtime.FormatStream SnakeEyes.Runtime.RadixRoundTrip.
Import ListNotations.
Local Open Scope Z_scope.

(* A replaceable decimal helper is selected only above 6000 digits.
   Avoid evaluating the corresponding 6001-digit integer. *)
Definition width := Z.to_nat 6001.
Definition large := repeat 49 width.
Definition changed := [50;51;52;53;54;55;56;57] ++ repeat 49 (width - 8).
Definition hidden : text := [0;104;105;100;100;101;110].
Definition literal_large := Literal false 10 false large.

Lemma repeated_valid n : scan 10 (repeat 49 n) = Valid (repeat 49 n).
Proof.
  induction n as [|n IH]; first done.
  change (prepend 49 (scan 10 (repeat 49 n)) = Valid (49 :: repeat 49 n)). by rewrite IH.
Qed.

Lemma prefix_ones n tail :
  LongInput.prefix (repeat 49 n ++ 0 :: tail) = repeat 49 n.
Proof.
  induction n as [|n IH]; first done.
  change (49 :: LongInput.prefix (repeat 49 n ++ 0 :: tail) = 49 :: repeat 49 n).
  by rewrite IH.
Qed.

Lemma prefix_large : LongInput.prefix (large ++ hidden) = large.
Proof. apply prefix_ones. Qed.

Lemma repeated_count n :
  count (Literal false 10 false (repeat 49 n)) = Z.of_nat n.
Proof.
  change (Z.of_nat (length (filter (fun c => negb (c =? 95)) (repeat 49 n))) = Z.of_nat n).
  have H : filter (fun c => negb (c =? 95)) (repeat 49 n) = repeat 49 n.
  { induction n; first done. cbn [repeat filter]. by rewrite IHn. }
  by rewrite H repeat_length.
Qed.

Lemma parses_large : parse 10 large = Parsed literal_large.
Proof.
  change (match scan 10 large with
    | Valid raw => Parsed (Literal false 10 false raw)
    | Invalid rem => BadLiteral (length large - rem) end = Parsed literal_large).
  by rewrite /large repeated_valid.
Qed.

Lemma calls_helper : uses_helper true literal_large = true.
Proof. rewrite /uses_helper /literal_large /large repeated_count. vm_compute. reflexivity. Qed.

Definition octets (s : text) := Forall (fun c => 0 <= c < 256) s.

Lemma ones_bytes n : octets (repeat 49 n).
Proof. induction n; constructor; [lia|done]. Qed.

Lemma changed_length : length changed = length large.
Proof.
  rewrite /changed /large length_app !repeat_length. change (8 + (width - 8) = width)%nat.
  reflexivity.
Qed.

Lemma large_bytes : octets large.
Proof. apply ones_bytes. Qed.

Lemma changed_bytes : octets changed.
Proof.
  unfold octets, changed. apply Forall_app. split; last apply ones_bytes.
  repeat constructor; lia.
Qed.

Lemma hidden_bytes : octets hidden.
Proof. repeat constructor; lia. Qed.

Lemma large_prefix_seen : firstn 8 (large ++ hidden) = repeat 49 8.
Proof. reflexivity. Qed.
Lemma changed_prefix_seen : firstn 8 (changed ++ hidden) = [50;51;52;53;54;55;56;57].
Proof. reflexivity. Qed.
