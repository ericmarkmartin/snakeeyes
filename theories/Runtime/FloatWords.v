From Stdlib Require Import ZArith List Bool Lia ssreflect.
From SnakeEyes.Runtime Require Import Text AsciiConversion DoubleText LongInput.
Require SnakeEyes.Runtime.RadixRoundTrip.
Import ListNotations.
Local Open Scope Z_scope.

(* strchr sees only the prefix before the first zero. Once it sees
   an underscore the separate scratch pass rejects any embedded zero. *)
Definition marked data := existsb (Z.eqb 95) (prefix data).
Definition starts_digit (s : text) := decimal_digit (hd 0 s).

Fixpoint placed (previous : bool) (s : text) : bool :=
  match s with
  | [] => true
  | c :: rest =>
      if c =? 95 then previous && starts_digit rest && placed false rest
      else placed (decimal_digit c) rest
  end.

Fixpoint last_digit (initial : bool) (s : text) : bool :=
  match s with [] => initial | c :: rest => last_digit (decimal_digit c) rest end.

Theorem placed_iff previous s :
  placed previous s = true <->
    forall pre post, s = pre ++ 95 :: post ->
      last_digit previous pre = true /\ starts_digit post = true.
Proof.
  revert previous. induction s as [|c rest IH]; intros previous.
  - split; last done. intros _ [|a pre] post; discriminate.
  - cbn [placed]. destruct (Z.eqb_spec c 95) as [->|Hne].
    + rewrite andb_true_iff andb_true_iff IH. split.
      * intros [Hpair Hrest] [|a pre] post.
        -- intros [= <-]. exact Hpair.
        -- intros [= <- He]. exact (Hrest pre post He).
      * intros H. split; first exact (H [] rest eq_refl).
        intros pre post ->. exact (H (95 :: pre) post eq_refl).
    + rewrite IH. split.
      * intros H [|a pre] post; first by intros [= ->].
        intros [= <- He]. exact (H pre post He).
      * intros H pre post ->. exact (H (c :: pre) post eq_refl).
Qed.

Definition strip (s : text) := filter (fun c => negb (c =? 95)) s.
Definition cleaned data :=
  if negb (existsb (Z.eqb 0) data) && placed false data
  then Some (strip data) else None.

Lemma contains_zero data : negb (existsb (Z.eqb 0) data) = true <-> ~In 0 data.
Proof.
  rewrite negb_true_iff -not_true_iff_false existsb_exists.
  split.
  - intros H Hin. apply H. by exists 0.
  - intros H (c & Hin & He). by apply Z.eqb_eq in He as <-.
Qed.

Lemma cleaned_iff data bytes :
  cleaned data = Some bytes <-> ~In 0 data /\ placed false data = true /\ bytes = strip data.
Proof.
  unfold cleaned. destruct (_ && _) eqn:H.
  - rewrite andb_true_iff contains_zero in H. split; first (intros [= <-]; tauto).
    by intros [_ [_ ->]].
  - split; first done. intros [Hz [Hp _]]. rewrite (proj2 (contains_zero data) Hz) Hp in H.
    done.
Qed.

Lemma strip_keep data c :
  c <> 95 -> In c (strip data) <-> In c data.
Proof.
  intros H. rewrite /strip filter_In negb_true_iff Z.eqb_neq. tauto.
Qed.

Lemma plain_words data :
  marked data = false -> ~In 0 data -> placed false data = true /\ strip data = data.
Proof.
  intros H Hz. rewrite /marked /prefix (RadixRoundTrip.prefix_full _ Hz) in H.
  clear Hz. suff : forall prev, placed prev data = true /\ strip data = data by apply.
  induction data as [|c rest IH]; intros prev; first done.
  cbn [existsb] in H. apply orb_false_iff in H as [Hc Hr].
  cbn [placed strip filter]. rewrite Z.eqb_sym Hc. cbn [negb].
  destruct (IH Hr (decimal_digit c)) as [Hp Hs]. split; first done. by f_equal.
Qed.

Definition left_trim s := trim space s.
Definition right_trim s := rev (trim space (rev s)).
Definition core s := right_trim (left_trim s).

Lemma trim_split test s :
  exists skipped, s = skipped ++ trim test s /\ Forall (fun c => test c = true) skipped.
Proof.
  induction s as [|c rest (skipped & He & Hf)].
  - exists []. split; constructor.
  - cbn [trim]. destruct (test c) eqn:Hc.
    + exists (c :: skipped). split; [by cbn [app]; f_equal|by constructor].
    + exists []. split; constructor.
Qed.

Lemma right_split s :
  exists tail, s = right_trim s ++ tail /\ Forall (fun c => space c = true) tail.
Proof.
  destruct (trim_split space (rev s)) as (pre & He & Hf).
  exists (rev pre). split; last by apply Forall_rev.
  rewrite /right_trim -rev_app_distr -He rev_involutive. done.
Qed.

Lemma trim_excludes s c :
  space c = false -> (In c (left_trim s) <-> In c s) /\
    (In c (right_trim s) <-> In c s).
Proof.
  intros Hc. destruct (trim_split space s) as (pre & He & Hpre).
  destruct (right_split s) as (post & Hs & Hpost).
  rewrite Forall_forall in Hpre. rewrite Forall_forall in Hpost.
  split; [rewrite {2}He in_app_iff|rewrite {2}Hs in_app_iff].
  - unfold left_trim. split; [auto|]. intros [Hin|Hin]; last done. by rewrite (Hpre c Hin) in Hc.
  - split; [auto|]. intros [Hin|Hin]; first done. by rewrite (Hpost c Hin) in Hc.
Qed.

Lemma nonempty_core s : left_trim s <> [] -> core s <> [].
Proof.
  unfold core. intros Hne Hnil. destruct (right_split (left_trim s)) as (post & He & Hpost).
  rewrite Hnil in He. cbn in He. rewrite -He in Hpost.
  clear - Hne Hpost. unfold left_trim in *. induction s as [|c rest IH]; first done.
  cbn [trim] in *. destruct (space c) eqn:Hc; first (by apply IH).
  inversion Hpost. congruence.
Qed.

(* Matching the trimmed end rules out every embedded NUL, including
   one between the last digit and trailing whitespace. *)
Lemma full_prefix s :
  (length (core s) <= length (prefix (left_trim s)))%nat ->
  ~In 0 s /\ prefix (left_trim s) = left_trim s.
Proof.
  intros Hlen. have Hz : ~In 0 s.
  { rewrite -(proj1 (trim_excludes s 0 eq_refl))
      -(proj2 (trim_excludes (left_trim s) 0 eq_refl)).
    destruct (right_split (left_trim s)) as (post & He & _).
    have Hshort : forall pre post, In 0 pre ->
      (length (prefix (pre ++ post)) < length pre)%nat.
    { clear. intros pre. induction pre as [|c rest IH]; first done.
      intros post Hin. cbn [app prefix RadixRoundTrip.prefix FormatStream.c_prefix length].
      destruct (Z.eqb_spec c 0); first (cbn; lia). destruct Hin as [H|H]; first done.
      cbn [length]. apply (proj1 (Nat.succ_lt_mono _ _)). by apply IH. }
    intros Hin. specialize (Hshort _ post Hin). rewrite -He in Hshort.
    unfold core in Hlen. lia. }
  split; first done. apply RadixRoundTrip.prefix_full.
  by rewrite (proj1 (trim_excludes s 0 eq_refl)).
Qed.
