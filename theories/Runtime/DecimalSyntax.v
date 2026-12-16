From Stdlib Require Import ZArith List Bool Lia ssreflect.
From SnakeEyes.Runtime Require Import Text AsciiConversion LongLiteral DecimalChars.
Import ListNotations.
Local Open Scope Z_scope.

(* A valid decimal cannot contain the question mark inserted by
   transform. Count the raw spelling too, before filtering separators. *)
Local Definition covers n data := ~In 63 data /\ (n <= length data)%nat.

Local Lemma cons_covers c n data :
  c <> 63 -> covers n data -> covers (S n) (c :: data).
Proof.
  intros H [Hq Hn]. split; simpl; [tauto|lia].
Qed.

Local Lemma trim_covers n data : covers n (trim space data) -> covers n data.
Proof.
  induction data as [|c rest IH]; first done. cbn [trim]. destruct (space c) eqn:Hc; last done.
  intros H. destruct (IH H) as [Hq Hn]. split; simpl; last lia. intros [->|Hin]; done.
Qed.

Local Lemma scan_covers data raw :
  scan 10 data = Valid raw -> covers (length raw) data.
Proof.
  revert raw. induction data as [|c rest IH]; intros raw.
  - intros [= <-]. split; [done|constructor].
  - cbn [scan]. destruct (digit c <? 10) eqn:Hd.
    + destruct (scan 10 rest) as [tail|] eqn:Hr; last done. intros [= <-].
      apply cons_covers; first by intros ->. by apply IH.
    + destruct (c =? 95) eqn:Hu.
      * destruct (starts_digit 10 rest); last done.
        destruct (scan 10 rest) as [tail|] eqn:Hr; last done. intros [= <-].
        apply cons_covers; first by intros ->. by apply IH.
      * destruct (trim space (c :: rest)) as [|k tail] eqn:Ht; last done.
        intros [= <-]. apply trim_covers. rewrite Ht. split; [done|constructor].
Qed.

(* Explicitly rule out stripping a base prefix at base ten. *)
Local Lemma decimal_prefix data : (10 =? LongLiteral.prefix data) = false.
Proof.
  destruct data as [|c [|d rest]]; first done.
  all: unfold LongLiteral.prefix.
  all: repeat match goal with
       | |- context [match ?x with _ => _ end] => destruct x; try reflexivity
       end.
  unfold prefix_base.
  repeat match goal with
  | |- context [match ?x with _ => _ end] => destruct x; try reflexivity
  end.
Qed.

Local Lemma sign_covers n data :
  covers n (snd (split_sign data)) -> covers n data.
Proof.
  destruct data as [|c rest]; first done.
  destruct (Z.eq_dec c 43) as [->|Hplus].
  { intros [Hq Hn]. change (~ In 63 rest) in Hq. change (n <= length rest)%nat in Hn.
    split; simpl; [intros [H|H]; [discriminate|tauto]|lia]. }
  destruct (Z.eq_dec c 45) as [->|Hminus].
  { intros [Hq Hn]. change (~ In 63 rest) in Hq. change (n <= length rest)%nat in Hn.
    split; simpl; [intros [H|H]; [discriminate|tauto]|lia]. }
  have He : split_sign (c :: rest) = (false,c :: rest).
  { unfold split_sign. repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try reflexivity; try contradiction
    end. }
  by rewrite He.
Qed.

Theorem decimal_syntax data lit :
  parse 10 data = Parsed lit -> ~In 63 data /\ count lit <= Z.of_nat (length data).
Proof.
  unfold parse. destruct (split_sign (trim space data)) as [neg body] eqn:Hs.
  rewrite (decimal_prefix body) Bool.orb_false_r Bool.andb_false_r.
  change (match validate 10 body with
    | Valid raw => Parsed (Literal neg 10 false raw)
    | Invalid rem => BadLiteral (length data - rem) end = Parsed lit ->
      ~In 63 data /\ count lit <= Z.of_nat (length data)).
  unfold validate. destruct (starts_digit 10 body); last done.
  destruct (scan 10 body) as [raw|] eqn:Hscan; last done.
  intros [= <-]. have Hraw : covers (length raw) data.
  { apply trim_covers, sign_covers. rewrite Hs. exact (scan_covers _ _ Hscan). }
  destruct Hraw as [Hq Hn]. split; first done.
  apply Nat2Z.inj_le. eapply Nat.le_trans; last exact Hn.
  pose proof (filter_length (fun c => negb (c =? 95)) raw).
  eapply Nat.le_trans; last (apply Nat.eq_le_incl; exact H). apply Nat.le_add_r.
Qed.

Corollary normalized_decimal ascii s lit :
  parse 10 (digits ascii s) = Parsed lit -> ~In 0 (digits ascii s) ->
  ~In 0 s /\ length (digits ascii s) = length s /\
  count lit <= Z.of_nat (length s).
Proof.
  intros Hparse Hz. destruct (decimal_syntax _ _ Hparse) as [Hq Hcount].
  destruct ascii; first done. cbn [digits] in *.
  have Hlen : length (transform s) = length s.
  { have H := conversion_complete s Hq. clear - H. induction H; simpl; congruence. }
  rewrite Hlen in Hcount. split; last done. by apply no_hidden_zero.
Qed.
