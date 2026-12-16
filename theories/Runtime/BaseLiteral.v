From Stdlib Require Import List Bool ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Text Conversion BaseDigits.
Require SnakeEyes.Runtime.AsciiConversion.
Require SnakeEyes.Runtime.FormatNumber.
Require SnakeEyes.Runtime.LongLiteral.
Import ListNotations.
Local Open Scope Z_scope.

Definition marker (b : Z) : text :=
  match b with
  | 2 => [48;98]
  | 8 => [48;111]
  | 16 => [48;120]
  | _ => []
  end.
Definition unsigned b n := marker b ++ digits b n.
Definition literal b n :=
  let body := unsigned b (Z.abs n) in
  if n <? 0 then 45 :: body else body.

Lemma scan_digits b s :
  valid_base b -> Forall (character b) s -> LongLiteral.scan b s = LongLiteral.Valid s.
Proof.
  intros Hb Hs. induction Hs as [|c rest Hc Hrest IH]; first done.
  destruct (valid_character b c Hb Hc) as [Hd _].
  cbn [LongLiteral.scan]. by rewrite (proj2 (Z.ltb_lt _ _) Hd) IH.
Qed.

Lemma validate_digits b n :
  valid_base b -> 0 <= n ->
  LongLiteral.validate b (digits b n) = LongLiteral.Valid (digits b n).
Proof.
  intros Hb Hn. destruct (digits_canonical b n Hb Hn) as [Hds [_ (c & rest & He & _)]].
  rewrite /LongLiteral.validate (scan_digits b _ Hb Hds).
  rewrite He in Hds *. inversion Hds as [|? ? Hc]; subst.
  by rewrite /LongLiteral.starts_digit (proj2 (Z.ltb_lt _ _) (proj1 (valid_character _ _ Hb Hc))).
Qed.

Lemma plain_sign b n :
  valid_base b ->
  LongLiteral.split_sign (AsciiConversion.trim AsciiConversion.space (literal b n)) =
    (n <? 0, unsigned b (Z.abs n)).
Proof.
  intros Hb. rewrite /literal. destruct (n <? 0); first done.
  destruct Hb as [-> | [-> | [-> | ->]]]; try done.
  destruct (digits_canonical 10 (Z.abs n) ltac:(unfold valid_base; lia) (Z.abs_nonneg n))
    as [Hds [_ (c & rest & He & _)]].
  rewrite /unsigned He in Hds *. inversion Hds as [|? ? Hc]; subst.
  destruct Hc as (d & Hd & ->).
  destruct (symbol_table d rest ltac:(lia)) as (_ & _ & Hspace & Hsign & _).
  change (LongLiteral.split_sign
    (if AsciiConversion.space (symbol d) then AsciiConversion.trim AsciiConversion.space rest
     else symbol d :: rest) = (false,symbol d :: rest)).
  by rewrite Hspace.
Qed.

Definition marked body := 0 <? LongLiteral.prefix body.
Definition radix body := if marked body then LongLiteral.prefix body else 10.
Definition payload body := if marked body then LongLiteral.strip_prefix body else body.
Definition leading_zero body := negb (marked body) && (hd 0 body =? 48).

Lemma strip_character a b d rest :
  0 <= d < 16 ->
  LongLiteral.strip_prefix (a :: b :: symbol d :: rest) = symbol d :: rest.
Proof.
  intros Hd. rewrite -(Z2Nat.id d (proj1 Hd)). remember (Z.to_nat d) as k.
  do 16 (destruct k as [|k]; first done). lia.
Qed.

Lemma decimal_head d rest :
  0 < d < 10 -> LongLiteral.prefix (symbol d :: rest) = 0.
Proof.
  intros Hd. rewrite -(Z2Nat.id d ltac:(lia)). remember (Z.to_nat d) as k.
  destruct k as [|k]; first lia. do 9 (destruct k as [|k]; first done). lia.
Qed.

Lemma decimal_unmarked n :
  0 <= n -> LongLiteral.prefix (digits 10 n) = 0.
Proof.
  intros Hn.
  destruct (digits_canonical 10 n ltac:(unfold valid_base; lia) Hn)
    as [Hds [_ (c & rest & He & Hz)]].
  rewrite He in Hds. inversion Hds as [|? ? Hc]; subst. destruct Hc as (d & Hd & ->).
  destruct (Z.eq_dec d 0) as [->|Hnz].
  - have -> : n = 0 by apply Hz. done.
  - rewrite He. apply decimal_head. lia.
Qed.

Lemma header b n :
  valid_base b -> 0 <= n ->
  radix (unsigned b n) = b /\ payload (unsigned b n) = digits b n /\
  (leading_zero (unsigned b n) = true -> n = 0).
Proof.
  intros Hb Hn. have Hbound := base_bounds b Hb.
  destruct (digits_canonical b n Hb Hn) as [Hds [_ (c & rest & He & Hz)]].
  rewrite He in Hds. inversion Hds as [|? ? Hc]; subst. destruct Hc as (d & Hd & ->).
  destruct Hb as [-> | [-> | [-> | ->]]].
  - rewrite /unsigned He. split; first done. split; last done.
    exact (strip_character 48 98 d rest ltac:(lia)).
  - rewrite /unsigned He. split; first done. split; last done.
    exact (strip_character 48 111 d rest ltac:(lia)).
  - change (radix (digits 10 n) = 10 /\ payload (digits 10 n) = digits 10 n /\
      (leading_zero (digits 10 n) = true -> n = 0)).
    rewrite /radix /payload /leading_zero /marked (decimal_unmarked n Hn).
    split; first done. split; first done. rewrite He.
    change ((symbol d =? 48) = true -> n = 0).
    by intros Hzero; apply Hz; apply Z.eqb_eq.
  - rewrite /unsigned He. split; first done. split; last done.
    exact (strip_character 48 120 d rest ltac:(lia)).
Qed.

Definition parsed b n :=
  LongLiteral.Literal (n <? 0) b (leading_zero (unsigned b (Z.abs n))) (digits b (Z.abs n)).

Lemma parse_literal b n :
  valid_base b -> LongLiteral.parse 0 (literal b n) = LongLiteral.Parsed (parsed b n).
Proof.
  intros Hb. rewrite /LongLiteral.parse (plain_sign b n Hb).
  have Hh := header b (Z.abs n) Hb (Z.abs_nonneg n).
  remember (unsigned b (Z.abs n)) as body. destruct Hh as [Hbase [Hrest _]].
  unfold parsed. rewrite -Heqbody.
  cbn -[LongLiteral.validate LongLiteral.prefix LongLiteral.strip_prefix digits literal].
  rewrite Bool.andb_true_r. fold (marked body) (radix body) (payload body) (leading_zero body).
  by rewrite Hbase Hrest (validate_digits b _ Hb (Z.abs_nonneg n)).
Qed.

Lemma plain_figures b n :
  valid_base b ->
  LongLiteral.figures (parsed b n) = digits b (Z.abs n).
Proof.
  intros Hb. destruct (digits_canonical b _ Hb (Z.abs_nonneg n)) as [Hdigits _].
  change (filter (fun c => negb (c =? 95)) (digits b (Z.abs n)) = digits b (Z.abs n)).
  induction Hdigits as [|c rest Hc _ IH]; first done.
  destruct (valid_character b c Hb Hc) as [_ Hne].
  by rewrite /= (proj2 (Z.eqb_neq c 95) Hne) /= IH.
Qed.

Lemma magnitude b n :
  valid_base b -> LongLiteral.magnitude (parsed b n) = Z.abs n.
Proof.
  intros Hb. rewrite /LongLiteral.magnitude (plain_figures _ _ Hb).
  exact (proj1 (proj2 (digits_canonical b _ Hb (Z.abs_nonneg n)))).
Qed.

Theorem round_trip b n :
  valid_base b -> LongLiteral.evaluate 0 (literal b n) = Some n.
Proof.
  intros Hb. rewrite /LongLiteral.evaluate (parse_literal b n Hb) (magnitude b n Hb).
  have Hzero := proj2 (proj2 (header b _ Hb (Z.abs_nonneg n))).
  change ((if leading_zero (unsigned b (Z.abs n)) && negb (Z.abs n =? 0)
    then None else Some (if n <? 0 then - Z.abs n else Z.abs n)) = Some n).
  destruct (leading_zero (unsigned b (Z.abs n))) eqn:Hlegacy.
  - have Habs := Hzero eq_refl. have -> : n = 0 by lia. done.
  - cbn [andb]. destruct (Z.ltb_spec n 0); f_equal; lia.
Qed.

Example binary_negative : literal 2 (-10) = [45;48;98;49;48;49;48].
Proof. reflexivity. Qed.
Example octal_zero : literal 8 0 = [48;111;48].
Proof. reflexivity. Qed.
Example hexadecimal_beyond_64 :
  literal 16 (2^80 + 255) = [48;120;49] ++ repeat 48 18 ++ [102;102].
Proof. reflexivity. Qed.
