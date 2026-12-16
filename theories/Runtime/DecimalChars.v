From Stdlib Require Import ZArith List Bool Lia ssreflect.
From SnakeEyes.Runtime Require Import Text.
Require SnakeEyes.Runtime.TextTransform.
Import ListNotations.
Local Open Scope Z_scope.

(* The zero code points of the 68 decimal digit runs in the pinned
   interpreter's Unicode 15.1 database. Each run is ten code points.
   docs/long-input.md describes the exhaustive comparison. *)
Definition zeroes : text :=
  [48;1632;1776;1984;2406;2534;2662;2790;
   2918;3046;3174;3302;3430;3558;3664;3792;
   3872;4160;4240;6112;6160;6470;6608;6784;
   6800;6992;7088;7232;7248;42528;43216;43264;
   43472;43504;43600;44016;65296;66720;68912;69734;
   69872;69942;70096;70384;70736;70864;71248;71360;
   71472;71904;72016;72784;73040;73120;73552;92768;
   92864;93008;120782;120792;120802;120812;120822;123200;
   123632;124144;125264;130032].

Definition contains c z := (z <=? c) && (c <? z + 10).
Definition decimal c := option_map (Z.sub c) (find (contains c) zeroes).

Lemma decimal_sound c d :
  decimal c = Some d -> 0 <= d < 10 /\ In (c - d) zeroes.
Proof.
  unfold decimal. destruct (find (contains c) zeroes) as [z|] eqn:H; last done.
  intros [= <-]. apply find_some in H as [Hin Hb].
  apply andb_true_iff in Hb as [Hl Hr]. apply Z.leb_le in Hl. apply Z.ltb_lt in Hr.
  split; first lia. by replace (c - (c - z)) with z by lia.
Qed.

Lemma decimal_complete c d :
  0 <= d < 10 -> In (c - d) zeroes -> decimal c = Some d.
Proof.
  have Htable : forallb (fun z =>
    forallb (fun i => match decimal (z + Z.of_nat i) with
      | Some x => x =? Z.of_nat i | None => false end) (seq 0 10)) zeroes = true.
  { vm_compute. reflexivity. }
  intros Hd Hin. apply forallb_forall with (x:=c-d) in Htable; last done.
  apply forallb_forall with (x:=Z.to_nat d) in Htable; last (apply in_seq; lia).
  rewrite Z2Nat.id in Htable; first lia. replace (c - d + d) with c in Htable by lia.
  destruct (decimal c) eqn:Heq; last done. f_equal. by apply Z.eqb_eq.
Qed.

(* ASCII characters, including U+001C through U+001F, are left for
   the narrower C whitespace test. The slow path tests ch < 127. *)
Definition character c : option Z :=
  if c <? 127 then Some c else
  if TextTransform.whitespace c then Some 32 else option_map (Z.add 48) (decimal c).

Fixpoint transform (s : text) : text :=
  match s with
  | [] => []
  | c :: rest =>
      match character c with
      | Some k => k :: transform rest
      | None => [63]
      end
  end.

Definition digits (ascii : bool) s := if ascii then s else transform s.

Lemma character_ascii c k :
  codepoint c -> character c = Some k -> 0 <= k < 128.
Proof.
  rewrite /codepoint /character. intros Hc. destruct (Z.ltb_spec c 127); first (intros [= <-]; lia).
  destruct (TextTransform.whitespace c); first (intros [= <-]; lia).
  destruct (decimal c) as [d|] eqn:Hd; last done.
  intros [= <-]. have Hb := proj1 (decimal_sound c d Hd). change (0 <= 48 + d < 128). lia.
Qed.

Lemma transformed_ascii s :
  valid_text s -> Forall (fun k => 0 <= k < 128) (transform s).
Proof.
  induction 1 as [|c rest Hc _ IH]; first constructor.
  cbn [transform]. destruct (character c) as [k|] eqn:Hk.
  - constructor; last done. exact (character_ascii c k Hc Hk).
  - constructor; [lia|constructor].
Qed.

Lemma transformed_length s : (length (transform s) <= length s)%nat.
Proof.
  induction s as [|c rest IH]; first done. cbn [transform].
  destruct (character c); simpl; lia.
Qed.

Lemma conversion_complete s :
  ~In 63 (transform s) -> Forall2 (fun c k => character c = Some k) s (transform s).
Proof.
  induction s as [|c rest IH]; first by constructor.
  cbn [transform]. destruct (character c) as [k|] eqn:Hk; simpl; intros H.
  - constructor; first done. apply IH. tauto.
  - tauto.
Qed.

Lemma no_hidden_zero s :
  ~In 63 (transform s) -> ~In 0 (transform s) -> ~In 0 s.
Proof.
  intros H. have Hcomplete := conversion_complete _ H. clear H.
  induction Hcomplete as [|c k rest out Hk _ IH]; first done.
  simpl. intros H [->|Hin]; last (apply IH; tauto).
  change (Some 0 = Some k) in Hk. by injection Hk as <-; tauto.
Qed.

Example mixed_scripts : transform [8195;45;1636;95;65298;160] = [32;45;52;95;50;32].
Proof. reflexivity. Qed.

Example superscript_stops : transform [1636;178;50] = [52;63].
Proof. reflexivity. Qed.
