From Stdlib Require Import String ZArith List Bool Lia ssreflect.
From SnakeEyes.Runtime Require Import Text Metadata AsciiConversion LongLiteral
  DoubleText DecimalChars FloatWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(* A partial lexical match never consumes the '?' terminator inserted
   by the Unicode decimal transformation. The suffix can still contain
   arbitrary characters. *)
Local Definition scanned (s tail : text) :=
  exists pre, s = pre ++ tail /\ ~In 63 pre.

Local Lemma empty s : scanned s s.
Proof. exists []. split; [done|simpl; tauto]. Qed.

Local Lemma join s mid tail :
  scanned s mid -> scanned mid tail -> scanned s tail.
Proof.
  intros (first & -> & Hf) (last & -> & Hl). exists (first ++ last).
  rewrite app_assoc in_app_iff. tauto.
Qed.

Local Lemma step c s tail :
  c <> 63 -> scanned s tail -> scanned (c :: s) tail.
Proof. intros Hc (p & -> & Hp). exists (c :: p). split; first done. simpl. tauto. Qed.

Local Lemma sign s neg body :
  split_sign s = (neg,body) -> scanned s body.
Proof.
  destruct s as [|c rest]; first (intros [= _ <-]; apply empty).
  destruct (Z.eq_dec c 43) as [->|Hplus].
  { intros [= _ <-]. apply step; [done|apply empty]. }
  destruct (Z.eq_dec c 45) as [->|Hminus].
  { intros [= _ <-]. apply step; [done|apply empty]. }
  have He : split_sign (c :: rest) = (false,c :: rest).
  { unfold split_sign. repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try reflexivity; try contradiction
    end. }
  rewrite He. intros [= _ <-]. apply empty.
Qed.

Local Lemma numbers s : scanned s (trim decimal_digit s).
Proof.
  destruct (trim_split decimal_digit s) as (pre & He & Hpre).
  exists pre. split; first done. intros Hin. rewrite Forall_forall in Hpre.
  by specialize (Hpre _ Hin).
Qed.

Local Lemma exponent s : scanned s (exponent_suffix s).
Proof.
  destruct s as [|c rest]; first apply empty.
  destruct (Z.eq_dec c 69) as [->|Hu]; last destruct (Z.eq_dec c 101) as [->|Hl].
  3: { have He : exponent_suffix (c :: rest) = c :: rest.
       { unfold exponent_suffix. repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x; try reflexivity; try contradiction
         end. }
       rewrite He. apply empty. }
  all: cbn [exponent_suffix]; destruct (split_sign rest) as [neg body] eqn:Hs.
  all: destruct body as [|k body]; first apply empty.
  all: destruct (decimal_digit k); last apply empty.
  all: apply step; first done.
  all: eapply join; [eapply sign; exact Hs|apply numbers].
Qed.

Local Lemma split s prefix rest :
  split_digits s = (prefix,rest) -> scanned s rest.
Proof. intros [= _ <-]. apply numbers. Qed.

Local Lemma dot tail fraction suffix :
  (match tail with 46 :: more => split_digits more | _ => ([],tail) end)
    = (fraction,suffix) -> scanned tail suffix.
Proof.
  destruct tail as [|c rest]; first (intros [= _ <-]; apply empty).
  destruct (Z.eq_dec c 46) as [->|Hdot].
  { intros H. apply step; first done. exact (split _ _ _ H). }
  have He : (match c :: rest with
              | 46 :: more => split_digits more | _ => ([],c :: rest) end)
    = ([],c :: rest).
  { repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try reflexivity; try contradiction
    end. }
  rewrite He. intros [= _ <-]. apply empty.
Qed.

Local Lemma decimal s tail : decimal_suffix s = Some tail -> scanned s tail.
Proof.
  rewrite /decimal_suffix. destruct (split_digits s) as [whole rest] eqn:Hw.
  destruct (match rest with
    | 46 :: more => split_digits more | _ => ([],rest) end) as [fraction suffix] eqn:Hf.
  destruct (whole ++ fraction); first done.
  destruct (_ && _); last done. intros [= <-].
  eapply join; first exact (split _ _ _ Hw).
  eapply join; first exact (dot _ _ _ Hf). apply exponent.
Qed.

Local Lemma word name s tail :
  ~In 63 name -> skip_word name s = Some tail -> scanned s tail.
Proof.
  revert s. induction name as [|a name IH]; intros [|c s] Hq.
  - intros [= <-]. apply empty.
  - intros [= <-]. apply empty.
  - done.
  - cbn [skip_word]. destruct (Z.eqb_spec (lower c) a) as [<-|]; last done.
    intros H. apply step.
    + intros ->. apply Hq. by left.
    + eapply IH; last exact H. intros Hin. apply Hq. by right.
Qed.

Local Lemma suffix s kind tail :
  scan_suffix s = (kind,tail) -> scanned s tail.
Proof.
  rewrite /scan_suffix. destruct (split_sign s) as [neg body] eqn:Hs.
  have Hbody := sign _ _ _ Hs. destruct (decimal_suffix body) as [rest|] eqn:Hd.
  { intros [= _ <-]. exact (join _ _ _ Hbody (decimal _ _ Hd)). }
  destruct (skip_word (ascii "inf") body) as [part|] eqn:Hi.
  - have Hpart : scanned body part.
    { eapply word; last exact Hi. simpl. intuition discriminate. }
    destruct (skip_word (ascii "inity") part) as [rest|] eqn:Hr.
    all: intros [= _ <-]; eapply join; first exact Hbody.
    all: eapply join; first exact Hpart.
    2: apply empty.
    eapply word; last exact Hr. simpl. intuition discriminate.
  - destruct (skip_word (ascii "nan") body) as [part|] eqn:Hn.
    + intros [= _ <-]. eapply join; first exact Hbody.
      eapply word; last exact Hn. simpl. intuition discriminate.
    + intros [= _ <-]. apply empty.
Qed.

Lemma scanned_digits s : ~In 63 (firstn (consumed (scan_input s)) s).
Proof.
  unfold scan_input. destruct (scan_suffix s) as [kind tail] eqn:Hs.
  destruct (suffix _ _ _ Hs) as (pre & -> & Hpre). cbn [consumed].
  rewrite length_app Nat.add_sub firstn_app firstn_all Nat.sub_diag app_nil_r. done.
Qed.

Lemma exact_digits s :
  consumed (scan_input (left_trim s)) = length (core s) -> ~In 63 s.
Proof.
  intros H. have Hfree := scanned_digits (left_trim s). rewrite H in Hfree.
  destruct (right_split (left_trim s)) as (post & He & _).
  change (left_trim s = core s ++ post) in He.
  rewrite He firstn_app firstn_all Nat.sub_diag app_nil_r in Hfree.
  rewrite -(proj1 (trim_excludes s 63 eq_refl))
    -(proj2 (trim_excludes (left_trim s) 63 eq_refl)). exact Hfree.
Qed.

Theorem normalized_float ascii s :
  let raw := digits ascii s in
  ~In 0 raw -> consumed (scan_input (left_trim (strip raw))) = length (core (strip raw)) ->
  ~In 0 s /\ length raw = length s.
Proof.
  intros raw Hz H. have Hfree := exact_digits _ H.
  rewrite strip_keep in Hfree; first done.
  subst raw. destruct ascii; first done. cbn [digits] in *. split; first by apply no_hidden_zero.
  have Hc := conversion_complete _ Hfree. clear - Hc. induction Hc; simpl; congruence.
Qed.
