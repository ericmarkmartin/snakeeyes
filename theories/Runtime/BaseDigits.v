From Stdlib Require Import List Bool ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Text Conversion.
Require SnakeEyes.Runtime.AsciiConversion.
Require SnakeEyes.Runtime.FormatNumber.
Require SnakeEyes.Runtime.LongLiteral.
Import ListNotations.
Local Open Scope Z_scope.

(* The writer uses the lowercase alphabet from the field formatter,
   with a bound computed from the actual integer, including integers
   wider than C machine words. *)
Definition symbol := FormatNumber.digit FormatNumber.LowerHex.
Definition character b c := exists d, 0 <= d < b /\ c = symbol d.

Lemma base_bounds b : valid_base b -> 2 <= b <= 16.
Proof. unfold valid_base. lia. Qed.

Lemma symbol_table d rest :
  0 <= d < 16 ->
  AsciiConversion.digit (symbol d) = d /\
  symbol d <> 95 /\ AsciiConversion.space (symbol d) = false /\
  LongLiteral.split_sign (symbol d :: rest) = (false,symbol d :: rest) /\
  (symbol d = 48 -> d = 0) /\
  (d < 10 -> AsciiConversion.prefix_base (symbol d) = 0).
Proof.
  intros Hd. rewrite -(Z2Nat.id d (proj1 Hd)).
  remember (Z.to_nat d) as k.
  do 16 (destruct k as [|k]; first by vm_compute; intuition discriminate).
  lia.
Qed.

Lemma valid_character b c :
  valid_base b -> character b c ->
  AsciiConversion.digit c < b /\ c <> 95.
Proof.
  intros Hb (d & Hd & ->). have Hbound := base_bounds b Hb.
  destruct (symbol_table d [] ltac:(lia)) as [-> [Hother _]]. lia.
Qed.

Fixpoint write b (fuel : nat) n : text :=
  match fuel with
  | O => []
  | S rest =>
      (if n <? b then [] else write b rest (n / b)) ++ [symbol (n mod b)]
  end.

Definition budget n := S (Z.to_nat (Z.log2 n)).
Definition digits b n := write b (budget n) n.
Definition accumulate b n c := b * n + AsciiConversion.digit c.

Lemma compatible_writer k fuel n :
  k <> FormatNumber.UpperHex ->
  write (FormatNumber.base k) fuel n = FormatNumber.write k fuel n.
Proof.
  intros Hk. revert n. induction fuel as [|fuel IH]; intros n; first done.
  simpl. rewrite IH. by destruct k.
Qed.

Lemma budget_covers b n :
  2 <= b -> 0 <= n -> n < b ^ Z.of_nat (budget n).
Proof.
  intros Hb Hn. rewrite /budget Nat2Z.inj_succ (Z2Nat.id _ (Z.log2_nonneg n)).
  eapply Z.lt_le_trans; last apply (Z.pow_le_mono_l 2 b _ ltac:(lia)).
  destruct (Z.eq_dec n 0) as [->|Hpos]; first done.
  exact (proj2 (Z.log2_spec n ltac:(lia))).
Qed.

Definition canonical b n s :=
  Forall (character b) s /\
  fold_left (accumulate b) s 0 = n /\
  exists c rest, s = c :: rest /\ (c = 48 -> n = 0).

Lemma write_canonical b fuel n :
  valid_base b -> fuel <> O -> 0 <= n < b ^ Z.of_nat fuel ->
  canonical b n (write b fuel n).
Proof.
  intros Hvalid. have Hb := base_bounds b Hvalid. revert n.
  induction fuel as [|fuel IH]; intros n Hfuel Hbound; first done.
  have Hr := Z.mod_pos_bound n b ltac:(lia).
  change (canonical b n
    ((if n <? b then [] else write b fuel (n / b)) ++ [symbol (n mod b)])).
  destruct (n <? b) eqn:Hsmall.
  - apply Z.ltb_lt in Hsmall. rewrite Z.mod_small; first lia.
    destruct (symbol_table n [] ltac:(lia)) as (Hdigit & _ & _ & _ & Hzero & _).
    split.
    + constructor; last constructor. exists n. split; [lia|done].
    + split; last by exists (symbol n), [].
      change (b * 0 + AsciiConversion.digit (symbol n) = n). lia.
  - apply Z.ltb_ge in Hsmall. rewrite Nat2Z.inj_succ Z.pow_succ_r in Hbound; first lia.
    have Hfuel' : fuel <> O by intros ->; rewrite Z.pow_0_r in Hbound; lia.
    have Hq : 0 < n / b < b ^ Z.of_nat fuel.
    { split; [apply Z.div_str_pos|apply Z.div_lt_upper_bound]; lia. }
    destruct (IH (n / b) Hfuel' ltac:(lia)) as (Hdigits & Hread & c & rest & Hfirst & Hzero).
    split.
    + apply Forall_app. split; first done. constructor; last constructor. by exists (n mod b).
    + split.
      * rewrite fold_left_app Hread /= /accumulate
          (proj1 (symbol_table (n mod b) [] ltac:(lia))).
        symmetry. by apply Z.div_mod; lia.
      * rewrite Hfirst. exists c, (rest ++ [symbol (n mod b)]).
        split; first done. intros Hz. have := Hzero Hz. lia.
Qed.

Theorem digits_canonical b n :
  valid_base b -> 0 <= n -> canonical b n (digits b n).
Proof.
  intros Hb Hn. apply write_canonical; [done|done|].
  split; first done. by apply budget_covers; first exact (proj1 (base_bounds b Hb)).
Qed.
