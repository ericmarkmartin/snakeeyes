From Stdlib Require Import List ZArith Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text ParseArgs ObjectFormat.

(* Extend the positional O decoder with a nonempty keyword-only group.
   Format suffixes remain opaque, even when they contain '$' or '|'. *)
Definition boundary (bytes : text) :=
  match bytes with
  | [] => None
  | b :: rest => if Z.eqb b 36 then Some rest else None
  end.

Definition tail n k bytes :=
  match boundary bytes with
  | Some more =>
      match units more with
      | (0,_) => None
      | (S j,rest) => if suffix rest then Some (Pattern n k (S j)) else None
      end
  | None => match k with
    | 0 => None
    | S _ => if suffix bytes then Some (Pattern n k 0) else None
    end
  end.

Definition read (bytes : text) : option pattern :=
  let '(n,rest) := units bytes in
  match optional_tail rest with
  | Some more => let '(k,after) := units more in tail n k after
  | None => if suffix rest then Some (Pattern n 0 0) else None
  end.

Lemma named_shape n k j :
  format (Pattern n k (S j)) = repeat 79%Z n ++
    124%Z :: (repeat 79%Z k ++ 36%Z :: repeat 79%Z (S j)).
Proof. by rewrite /format /= Nat.add_succ_r. Qed.

Lemma with_optional n k bytes :
  units bytes = (0,bytes) ->
  read (repeat 79%Z n ++ 124%Z :: (repeat 79%Z k ++ bytes)) = tail n k bytes.
Proof.
  intros H. rewrite /read (run_units n (124%Z :: _) eq_refl).
  change ((let '(a,b) := units (repeat 79%Z k ++ bytes) in tail n a b) = tail n k bytes).
  by rewrite (run_units _ _ H).
Qed.

Theorem read_matches p bytes : matches p bytes -> read bytes = Some p.
Proof.
  destruct p as [n k [|j]]; unfold matches.
  - rewrite body_shape with_suffix. intros (s & -> & Hs). rewrite -app_assoc.
    destruct k as [|k].
    + rewrite /read (run_units n s (suffix_units s Hs)).
      apply suffix_shape in Hs as [->|[more [-> | ->]]]; done.
    + rewrite (with_optional n (S k) s (suffix_units s Hs)).
      apply suffix_shape in Hs as [->|[more [-> | ->]]]; done.
  - rewrite named_shape with_suffix. intros (s & -> & Hs).
    rewrite -app_assoc. cbn [app]. rewrite -app_assoc. cbn [app]. rewrite (with_optional n k (36%Z :: repeat 79%Z (S j) ++ s) eq_refl).
    rewrite /tail.
    change (match units (repeat 79%Z (S j) ++ s) with
      | (0,_) => None
      | (S k',rest) => if suffix rest then Some (Pattern n k (S k')) else None
      end = Some (Pattern n k (S j))).
    by rewrite (run_units _ _ (suffix_units s Hs)) Hs.
Qed.

Lemma boundary_shape bytes more :
  boundary bytes = Some more -> bytes = 36%Z :: more.
Proof.
  destruct bytes as [|b rest]; first done. simpl.
  destruct (Z.eqb b 36) eqn:H; last done. apply Z.eqb_eq in H as ->. by intros [= <-].
Qed.

Theorem read_exact p bytes : read bytes = Some p <-> matches p bytes.
Proof.
  split; last apply read_matches.
  unfold read. destruct (units bytes) as [n rest] eqn:Hn.
  rewrite (units_prefix _ _ _ Hn). destruct (optional_tail rest) as [more|] eqn:Htail.
  - apply optional_head in Htail as ->.
    destruct (units more) as [k after] eqn:Hk. rewrite (units_prefix _ _ _ Hk) /tail.
    destruct (boundary after) as [latter|] eqn:Hb.
    + apply boundary_shape in Hb as ->.
      destruct (units latter) as [[|j] s] eqn:Hj; first done.
      destruct (suffix s) eqn:Hs; last done. intros [= <-].
      rewrite /matches named_shape with_suffix. exists s. split; last done.
      rewrite -app_assoc. cbn [app]. rewrite -app_assoc. cbn [app].
      by rewrite (units_prefix _ _ _ Hj).
    + destruct k as [|k]; first done. destruct (suffix after) eqn:Hafter; last done.
      intros [= <-]. rewrite /matches body_shape with_suffix. exists after. split; last done.
      by rewrite -app_assoc.
  - destruct (suffix rest) eqn:Hs; last done. intros [= <-].
    rewrite /matches body_shape app_nil_r with_suffix. by exists rest.
Qed.

Theorem unique p q bytes : matches p bytes -> matches q bytes -> p = q.
Proof. rewrite -!read_exact. congruence. Qed.
