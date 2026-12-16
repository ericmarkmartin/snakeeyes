From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text ParseArgs.

(* Decode the positional O-only language. The suffix after ':' or ';'
   is metadata, even when it contains more unit or separator bytes. *)
Fixpoint units (bytes : text) : nat * text :=
  match bytes with
  | [] => (0,[])
  | b :: rest =>
      if Z.eqb b 79 then let '(n,tail) := units rest in (S n,tail)
      else (0,bytes)
  end.
Definition suffix (bytes : text) :=
  match bytes with [] => true | b :: _ => Z.eqb b 58 || Z.eqb b 59 end.
Definition optional_tail (bytes : text) :=
  match bytes with
  | [] => None
  | b :: rest => if Z.eqb b 124 then Some rest else None
  end.
Definition read (bytes : text) : option pattern :=
  let '(n,rest) := units bytes in
  match optional_tail rest with
  | Some more =>
      match units more with
      | (0,_) => None
      | (S k,tail) => if suffix tail then Some (Pattern n (S k) 0) else None
      end
  | None => if suffix rest then Some (Pattern n 0 0) else None
  end.

Lemma units_prefix bytes n rest :
  units bytes = (n,rest) -> bytes = repeat 79%Z n ++ rest.
Proof.
  revert n rest. induction bytes as [|b bytes IH]; intros n rest H.
  - by injection H as <- <-.
  - simpl in H. destruct (Z.eqb b 79) eqn:Hb; last by injection H as <- <-.
    apply Z.eqb_eq in Hb as ->. destruct (units bytes) as [k tail] eqn:Hk.
    injection H as <- <-. simpl. by rewrite (IH k tail eq_refl).
Qed.

Lemma run_units n tail : units tail = (0,tail) ->
  units (repeat 79%Z n ++ tail) = (n,tail).
Proof. intros H. induction n as [|n IH]; first done. simpl. by rewrite IH. Qed.

Lemma suffix_shape tail :
  suffix tail = true <->
  tail = [] \/ exists s, tail = 58%Z :: s \/ tail = 59%Z :: s.
Proof.
  split; last by intros [->|[s [-> | ->]]].
  destruct tail as [|b tail]; first by left.
  intros H. right. exists tail. simpl in H. rewrite orb_true_iff !Z.eqb_eq in H.
  destruct H as [-> | ->]; auto.
Qed.

Lemma optional_head rest more :
  optional_tail rest = Some more -> rest = 124%Z :: more.
Proof.
  destruct rest as [|b tail]; first done. simpl.
  destruct (Z.eqb b 124) eqn:Hb; last done. apply Z.eqb_eq in Hb as ->. by intros [= <-].
Qed.

Lemma suffix_units tail :
  suffix tail = true -> units tail = (0,tail).
Proof. rewrite suffix_shape. by intros [->|[s [-> | ->]]]. Qed.

Lemma with_suffix body bytes :
  matches_body body bytes <-> exists tail, bytes = body ++ tail /\ suffix tail = true.
Proof.
  split.
  - intros [->|[s [-> | ->]]].
    + exists []. by rewrite app_nil_r.
    + by exists (58%Z :: s).
    + by exists (59%Z :: s).
  - intros [tail [-> Ht]]. apply suffix_shape in Ht as [->|[s [-> | ->]]].
    + left. by rewrite app_nil_r.
    + right. exists s. auto.
    + right. exists s. auto.
Qed.

Lemma body_shape n k :
  format (Pattern n k 0) = repeat 79%Z n ++
    match k with 0 => [] | S _ => 124%Z :: repeat 79%Z k end.
Proof. rewrite /format /= Nat.add_0_r !app_nil_r. by destruct k. Qed.

Theorem read_matches p bytes :
  matches p bytes -> keyword_only p = 0 -> read bytes = Some p.
Proof.
  destruct p as [n k kw]. intros H Hkw. cbn in Hkw. subst kw.
  unfold matches in H. rewrite body_shape with_suffix in H.
  destruct H as [tail [-> Ht]]. rewrite /read -app_assoc.
  destruct k as [|k].
  - rewrite (run_units n tail (suffix_units tail Ht)).
    apply suffix_shape in Ht as [->|[s [-> | ->]]]; done.
  - rewrite (run_units n ((124%Z :: repeat 79%Z (S k)) ++ tail) eq_refl).
    change (match units (repeat 79%Z (S k) ++ tail) with
      | (0,_) => None
      | (S k',s) => if suffix s then Some (Pattern n (S k') 0) else None
      end = Some (Pattern n (S k) 0)).
    by rewrite (run_units _ _ (suffix_units tail Ht)) Ht.
Qed.

Theorem read_exact p bytes :
  read bytes = Some p <-> matches p bytes /\ keyword_only p = 0.
Proof.
  split; last by intros [Hbody Hkw]; apply read_matches.
  unfold read. destruct (units bytes) as [n rest] eqn:Hn.
  rewrite (units_prefix _ _ _ Hn). destruct (optional_tail rest) as [more|] eqn:Htail.
  - apply optional_head in Htail as ->.
    destruct (units more) as [[|k] tail] eqn:Hk; first done.
    destruct (suffix tail) eqn:Ht; last done. intros [= <-]. split; last done.
    rewrite /matches body_shape with_suffix. exists tail. split; last done.
    by rewrite -app_assoc (units_prefix _ _ _ Hk).
  - destruct (suffix rest) eqn:Ht; last done. intros [= <-].
    split; last done. rewrite /matches body_shape app_nil_r with_suffix. by exists rest.
Qed.

Corollary unambiguous p q bytes :
  matches p bytes -> keyword_only p = 0 -> matches q bytes -> keyword_only q = 0 -> p = q.
Proof.
  intros Hp Kp Hq Kq. have H := read_matches p bytes Hp Kp.
  rewrite (read_matches q bytes Hq Kq) in H. by injection H.
Qed.
