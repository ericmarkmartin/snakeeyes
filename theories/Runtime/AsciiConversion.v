From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Text.
Import ListNotations.
Local Open Scope Z_scope.

(* The byte tables in Python/pyctype.c are independent of the locale. *)
Definition lower c := if (65 <=? c) && (c <=? 90) then c + 32 else c.

Fixpoint difference (s t : text) : Z :=
  match s, t with
  | [], [] => 0
  | [], b :: _ => - b
  | a :: _, [] => a
  | a :: u, b :: v => if a =? b then difference u v else a - b
  end.

Definition clip (count : option Z) (s : text) :=
  match count with None => s | Some n => firstn (Z.to_nat n) s end.

Definition compare_bytes count s t :=
  difference (map lower (clip count s)) (map lower (clip count t)).

Lemma equal_folded count s t :
  map lower (clip count s) = map lower (clip count t) ->
  compare_bytes count s t = 0.
Proof.
  intros H. unfold compare_bytes. rewrite H. clear H. induction (map lower (clip count t));
    [reflexivity|]. simpl. rewrite Z.eqb_refl. assumption.
Qed.

Lemma difference_zero s t :
  Forall (fun c => c <> 0) s -> Forall (fun c => c <> 0) t ->
  difference s t = 0 -> s = t.
Proof.
  revert t. induction s as [|a s IH]; intros [|b t] Hs Ht Heq; simpl in Heq.
  - reflexivity.
  - inversion Ht. lia.
  - inversion Hs. lia.
  - destruct (a =? b) eqn:H.
    + apply Z.eqb_eq in H. subst. f_equal. apply IH; inversion Hs; inversion Ht; auto.
    + apply Z.eqb_neq in H. lia.
Qed.

Definition space c := (c =? 32) || ((9 <=? c) && (c <=? 13)).
Fixpoint trim (test : Z -> bool) (s : text) :=
  match s with [] => [] | x :: xs => if test x then trim test xs else s end.

Definition digit c :=
  if (48 <=? c) && (c <=? 57) then c - 48 else
  if (97 <=? lower c) && (lower c <=? 122) then lower c - 87 else 37.

Definition prefix_base c :=
  match lower c with 120 => 16 | 111 => 8 | 98 => 2 | _ => 0 end.

Definition valid_base b := b = 0 \/ 2 <= b <= 36.

(* Keep scanning after overflow so the reported end position remains
   exact. Saturation avoids building arbitrarily large integers. *)
Fixpoint digits ceiling base acc (s : text) : Z * text :=
  match s with
  | c :: rest =>
      if digit c <? base then digits ceiling base (Z.min ceiling (base * acc + digit c)) rest
      else (acc, s)
  | [] => (acc, [])
  end.

Definition start_digits ceiling base s :=
  if (2 <=? base) && (base <=? 36) then digits ceiling base 0 s else (0, s).

(* A bare or malformed prefix consumes just its leading zero. With base
   zero and no prefix CPython consumes a run of zeros and following
   whitespace, even when another decimal digit follows. *)
Definition magnitude ceiling base (s : text) :=
  let normal := start_digits ceiling (if base =? 0 then 10 else base) s in
  match s with
  | head :: c :: rest => if head =? 48 then
      let rad := prefix_base c in
      if (0 <? rad) && ((base =? 0) || (base =? rad)) then
        if digit (hd 0 rest) <? rad then digits ceiling rad 0 rest
        else (0, c :: rest)
      else if base =? 0 then (0, trim space (trim (Z.eqb 48) (c :: rest)))
      else normal
    else normal
  | _ => normal
  end.

Inductive kind := SignedLong | UnsignedLong.
Record scan := Scan { number : Z; consumed : nat; overflow : bool }.

Definition sign which (s : text) : bool * text :=
  match which, s with
  | SignedLong, 45 :: rest => (true, trim space rest)
  | SignedLong, 43 :: rest => (false, trim space rest)
  | _, _ => (false, s)
  end.

(* [half] is the magnitude of LONG_MIN. Both signs of signed overflow
   return LONG_MAX, and the end pointer still advances over every digit. *)
Definition parse half which base input :=
  let '(negative, body) := sign which (trim space input) in
  let '(value, suffix) := magnitude (2 * half) base body in
  let pos := (length input - length suffix)%nat in
  match which with
  | UnsignedLong =>
      if value <? 2 * half then Scan value pos false else Scan (2 * half - 1) pos true
  | SignedLong =>
      let result := if negative then -value else value in
      if (-half <=? result) && (result <? half) then Scan result pos false
      else Scan (half - 1) pos true
  end.

Definition delimiter input pos := hd 0 (skipn pos (input : text)).

Lemma consumed_bound half which base input :
  (consumed (parse half which base input) <= length input)%nat.
Proof.
  unfold parse. destruct (sign _ _) as [negative body]. destruct (magnitude _ _ _).
  destruct which; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    simpl; lia.
Qed.

Lemma digit_nonnegative c : 0 <= digit c.
Proof.
  unfold digit. destruct (_ && _) eqn:H; [apply andb_true_iff in H as [H _]; apply Z.leb_le in H|].
  - lia.
  - clear H. destruct ((97 <=? lower c) && (lower c <=? 122)) eqn:K; [|lia]. apply andb_true_iff in K as [K _].
    apply Z.leb_le in K. lia.
Qed.

Lemma digits_nonnegative ceiling base acc s :
  0 <= ceiling -> 0 <= base -> 0 <= acc -> 0 <= fst (digits ceiling base acc s).
Proof.
  intros Hc Hb. revert acc. induction s as [|c rest IH]; intros acc Ha; simpl; [assumption|].
  destruct (digit c <? base); [apply IH|assumption].
  pose proof (digit_nonnegative c). pose proof (Z.mul_nonneg_nonneg _ _ Hb Ha). lia.
Qed.

Lemma start_nonnegative ceiling base s :
  0 <= ceiling -> 0 <= fst (start_digits ceiling base s).
Proof.
  intros H. unfold start_digits. destruct (_ && _) eqn:K; [|simpl; lia].
  apply andb_true_iff in K as [K _]. apply Z.leb_le in K.
  apply digits_nonnegative; lia.
Qed.

Lemma magnitude_nonnegative ceiling base s :
  0 <= ceiling -> 0 <= fst (magnitude ceiling base s).
Proof.
  intros H. unfold magnitude. destruct s as [|a [|c rest]]; try (apply start_nonnegative; assumption).
  destruct (a =? 48); [|apply start_nonnegative; assumption].
  destruct (_ && _) eqn:K.
  - apply andb_true_iff in K as [K _]. apply Z.ltb_lt in K.
    destruct (digit _ <? _); [apply digits_nonnegative; lia|simpl; lia].
  - destruct (base =? 0); [simpl; lia|apply start_nonnegative; assumption].
Qed.

Lemma number_bound half which base input :
  0 < half ->
  match which with
  | SignedLong => -half <= number (parse half which base input) < half
  | UnsignedLong => 0 <= number (parse half which base input) < 2 * half
  end.
Proof.
  intros H. unfold parse. destruct (sign _ _) as [negative body].
  pose proof (magnitude_nonnegative (2*half) base body ltac:(lia)) as Hvalue.
  destruct (magnitude _ _ _) as [value tail]. simpl in Hvalue.
  destruct which.
  - destruct (_ && _) eqn:K; [apply andb_true_iff in K as [Hlo Hhi]|simpl; lia].
    apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi. simpl. lia.
  - destruct (value <? 2 * half) eqn:K; [apply Z.ltb_lt in K|]; cbn [number]; lia.
Qed.

Example spaced_sign : parse 128 SignedLong 0 [32;45;32;48;120;56;48;33] = Scan (-128) 7 false.
Proof. reflexivity. Qed.
Example short_prefix : parse 128 UnsignedLong 0 [48;98;50] = Scan 0 1 false.
Proof. reflexivity. Qed.
Example automatic_zeros : parse 128 UnsignedLong 0 [48;48;32;49] = Scan 0 3 false.
Proof. reflexivity. Qed.
Example negative_overflow : parse 128 SignedLong 10 [45;49;50;57;48;33] = Scan 127 5 true.
Proof. reflexivity. Qed.
