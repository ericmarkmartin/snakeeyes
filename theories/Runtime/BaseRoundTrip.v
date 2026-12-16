From Stdlib Require Import List Bool ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Text Conversion BaseDigits BaseLiteral.
Require SnakeEyes.Runtime.Integral.
Require SnakeEyes.Runtime.LongLiteral.
Require SnakeEyes.Runtime.LongConversion.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ascii_symbol d : 0 <= d < 16 -> 0 < symbol d < 128.
Proof.
  intros Hd. rewrite -(Z2Nat.id d (proj1 Hd)). remember (Z.to_nat d) as k.
  do 16 (destruct k as [|k]; first by vm_compute; intuition discriminate).
  lia.
Qed.

Lemma literal_ascii b n :
  valid_base b -> Forall (fun c => 0 < c < 128) (literal b n).
Proof.
  intros Hb. have Hbound := base_bounds b Hb.
  have Hunsigned : Forall (fun c => 0 < c < 128) (unsigned b (Z.abs n)).
  { apply Forall_app. split.
    - destruct Hb as [-> | [-> | [-> | ->]]]; repeat constructor; lia.
    - have Hds := proj1 (digits_canonical b _ Hb (Z.abs_nonneg n)).
      eapply Forall_impl; last exact Hds.
      intros c (d & Hd & ->). apply ascii_symbol. lia. }
  unfold literal. destruct (n <? 0); last done. constructor; [lia|done].
Qed.

Lemma literal_bytes b n :
  valid_base b ->
  flat_map utf8_char (literal b n) = literal b n /\
  existsb surrogate (literal b n) = false /\ ~In 0 (literal b n).
Proof.
  intros Hb. have H := literal_ascii b n Hb.
  induction H as [|c s Hc Hs [He [Hsurr Hnul]]]; first by simpl; auto.
  cbn [flat_map utf8_char existsb surrogate In].
  rewrite He Hsurr /utf8_char /surrogate (proj2 (Z.ltb_lt _ _) (proj2 Hc))
    (proj2 (Z.leb_gt 55296 c) ltac:(lia)).
  simpl. intuition lia.
Qed.

Section Parsing.
  Context {W O E : Type}.
  Variable model : LongConversion.long_model W O E.

  Lemma trusted_parser b n w :
    b <> 10 \/ LongLiteral.count (parsed b n) <= 6000 \/
      LongConversion.trusted_helper model w ->
    LongConversion.faithful model w (parsed b n).
  Proof.
    intros [Hb|[Hcount|Htrust]]; last by right.
    - left. unfold LongLiteral.uses_helper.
      change (LongLiteral.base (parsed b n) =? 10) with (b =? 10).
      by rewrite (proj2 (Z.eqb_neq _ _) Hb) andb_false_r.
    - left. unfold LongLiteral.uses_helper.
      by rewrite (proj2 (Z.ltb_ge _ _) Hcount) andb_false_r.
  Qed.

  Lemma parsed_round_trip b n w x after written :
    valid_base b ->
    LongConversion.faithful model w (parsed b n) ->
    LongConversion.from_string model (literal b n) 0 w (Returned x) after written ->
    written = Some (length (literal b n)) /\
    LongConversion.limited model w (parsed b n) = false /\
    Integral.integer_payload (LongConversion.integers model) after x = Some n.
  Proof.
    intros Hb Hfaith Hcall.
    destruct (LongConversion.parsed_integer _ _ _ _ _ _ _ Hcall)
      as [Hend (lit & z & Hlit & Hlimited & Hpayload & Heval)].
    rewrite (parse_literal b n Hb) in Hlit. injection Hlit as <-.
    specialize (Heval Hfaith). rewrite (round_trip b n Hb) in Heval.
    injection Heval as <-. by auto.
  Qed.
End Parsing.
