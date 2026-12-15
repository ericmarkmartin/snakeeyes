From Stdlib Require Import List ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Text.
Import ListNotations.
Local Open Scope Z_scope.

(* Integer conversions shared by the bytes and Unicode formatters.
   Signed fields use a separate sign. Unsigned fields already contain
   their promoted, nonnegative C value. *)
Inductive radix := Octal | Decimal | LowerHex | UpperHex.
Definition base k := match k with Octal => 8 | Decimal => 10 | _ => 16 end.
Definition letter k := match k with UpperHex => 65 | _ => 97 end.
Definition digit k d := if d <? 10 then 48 + d else letter k + d - 10.
Definition value k c :=
  if (48 <=? c) && (c <? 58) then Some (c - 48)
  else if (letter k <=? c) && (c <? letter k + 6) then Some (c - letter k + 10)
  else None.

Fixpoint write k (fuel : nat) n : text :=
  match fuel with
  | O => []
  | S fuel =>
      (if n <? base k then [] else write k fuel (n / base k)) ++ [digit k (n mod base k)]
  end.

(* A 64-bit magnitude needs at most 22 octal digits. *)
Definition digits k n := write k 22 n.

Definition accumulate k (v : option Z) c :=
  match v,value k c with
  | Some n,Some d => if d <? base k then Some (base k * n + d) else None
  | _,_ => None
  end.
Definition read k (s : text) := fold_left (accumulate k) s (Some 0).

Lemma digit_inverse k d :
  0 <= d < base k -> value k (digit k d) = Some d.
Proof.
  intros H. unfold value, digit. destruct (d <? 10) eqn:Hd.
  - apply Z.ltb_lt in Hd.
    replace (48 <=? 48 + d) with true by (symmetry; apply Z.leb_le; lia).
    replace (48 + d <? 58) with true by (symmetry; apply Z.ltb_lt; lia).
    by replace (48 + d - 48) with d by lia.
  - apply Z.ltb_ge in Hd.
    have Hletter : 65 <= letter k by destruct k; simpl; lia.
    have Hbase : base k <= 16 by destruct k; simpl; lia.
    replace (letter k + d - 10 <? 58) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite Bool.andb_false_r.
    replace (letter k <=? letter k + d - 10) with true by (symmetry; apply Z.leb_le; lia).
    replace (letter k + d - 10 <? letter k + 6) with true by (symmetry; apply Z.ltb_lt; lia).
    by replace (letter k + d - 10 - letter k + 10) with d by lia.
Qed.

Lemma read_snoc k s n d :
  read k s = Some n -> 0 <= d < base k ->
  read k (s ++ [digit k d]) = Some (base k * n + d).
Proof.
  intros H Hd. unfold read in *. rewrite fold_left_app H /= /accumulate (digit_inverse _ _ Hd).
  by rewrite (proj2 (Z.ltb_lt _ _) (proj2 Hd)).
Qed.

Lemma read_write k fuel n :
  fuel <> O -> 0 <= n < base k ^ Z.of_nat fuel ->
  read k (write k fuel n) = Some n.
Proof.
  revert n. induction fuel as [|fuel IH]; intros n Hfuel H; first done.
  have Hb : 1 < base k by destruct k; simpl; lia.
  have Hr := Z.mod_pos_bound n (base k) ltac:(lia).
  change (read k ((if n <? base k then [] else write k fuel (n / base k))
     ++ [digit k (n mod base k)]) = Some n).
  destruct (n <? base k) eqn:Hsmall.
  - apply Z.ltb_lt in Hsmall.
    rewrite (read_snoc _ [] 0 _ eq_refl Hr) Z.mod_small; first lia. f_equal. lia.
  - apply Z.ltb_ge in Hsmall. rewrite Nat2Z.inj_succ Z.pow_succ_r in H; first lia.
    have Hfuel' : fuel <> O by intros ->; rewrite Z.pow_0_r in H; lia.
    have Hq : 0 <= n / base k < base k ^ Z.of_nat fuel.
    { split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia. }
    rewrite (read_snoc _ _ _ _ (IH _ Hfuel' Hq) Hr). f_equal. by symmetry; apply Z.div_mod; lia.
Qed.

Theorem read_digits k n :
  0 <= n < 2 ^ 64 -> read k (digits k n) = Some n.
Proof.
  intros H. apply read_write; first done.
  have Hcap : 2 ^ 64 <= base k ^ Z.of_nat 22 by destruct k; vm_compute; discriminate.
  lia.
Qed.

Definition pad (left : bool) (width : Z) (s : text) :=
  let extra := repeat 32 (Z.to_nat (width - character_count s)) in
  if left then s ++ extra else extra ++ s.

Definition number (k : radix) (left zero : bool) (width precision n : Z) :=
  let sign := if n <? 0 then [45] else [] in
  let magnitude := digits k (Z.abs n) in
  let count := character_count magnitude in
  let minimum := if zero && negb left then Z.max (width - character_count sign) precision
                 else precision in
  let zeros := repeat 48 (Z.to_nat (minimum - count)) in
  pad left width (sign ++ zeros ++ magnitude).

Example format_sign : number Decimal false true 6 3 (-17) = [45;48;48;48;49;55].
Proof. reflexivity. Qed.
Example format_left : number UpperHex true true 5 3 254 = [48;70;69;32;32].
Proof. reflexivity. Qed.
Example uint64_max : digits LowerHex (2 ^ 64 - 1) = repeat 102 16.
Proof. reflexivity. Qed.
Example int64_min : read Decimal (digits Decimal (Z.abs (-(2 ^ 63)))) = Some (2 ^ 63).
Proof. reflexivity. Qed.
