From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Number SequenceStorage HashProbe
  SetInsertion SetAdd SetRemoval SetStorage SetCells.

(* A compact collision profile. The prefix covers exactly the nonempty
   buckets, with None for a tombstone. During publication there may be
   no spare bucket. Each externally observable state retains a spare. *)
Section Prefix.
  Context {Id : Type} {maximum : Z}.
  Variable common : hash_value maximum.
  Implicit Types (t : hash_table Id) (xs : list (option Id)) (i : nat).

  Definition bucket i (v : option (option Id)) :=
    match v with
    | None => EmptyBucket
    | Some None => DeletedBucket
    | Some (Some _) => Occupied i
    end.

  Definition record_at (v : option (option Id)) :=
    match v with
    | Some (Some key) => Some (HashEntry key (hash_Z common) (Some key))
    | _ => None
    end.

  Definition layout t xs :=
    (forall i, bucket_index t (Z.of_nat i) = bucket i (xs !! i)) /\
    (forall i, row t i = record_at (xs !! i)) /\
    (forall n, (n < 0)%Z -> bucket_index t n = EmptyBucket).

  Definition fits t xs := (Z.of_nat (length xs) <= capacity t)%Z.

  Definition valid_prefix t xs :=
    layout t xs /\ (Z.of_nat (length xs) < capacity t)%Z /\ NoDup (occupied xs).

  Lemma empty_prefix stamp : valid_prefix (empty_table stamp) [].
  Proof.
    split; last by split; [simpl; lia|constructor].
    split; last split; intros i; by destruct i.
  Qed.

  Lemma layout_aligned t xs : layout t xs -> aligned t.
  Proof.
    intros [Hidx _] i j. rewrite Hidx. destruct (xs !! i) as [[key|]|]; by intros [=].
  Qed.

  Lemma read_layout t xs i : layout t xs ->
    resident_at t (Z.of_nat i) =
      match xs !! i with Some (Some key) => Some (Z.of_nat i,key) | _ => None end.
  Proof.
    intros [Hidx [Hrow _]]. rewrite /resident_at Hidx.
    destruct (xs !! i) as [[key|]|] eqn:Hi; try done. by rewrite /= Hrow Hi.
  Qed.

  Lemma read_bounds t xs j key : layout t xs -> fits t xs ->
    resident_at t j = Some (j,key) ->
    in_bounds t j /\ xs !! Z.to_nat j = Some (Some key).
  Proof.
    intros Hlayout Hfits Hread. destruct (Z_lt_ge_dec j 0) as [Hneg|Hpos].
    { by rewrite /resident_at (proj2 (proj2 Hlayout) _ Hneg) in Hread. }
    have Hnat : Z.of_nat (Z.to_nat j) = j by lia.
    rewrite -Hnat (read_layout _ _ _ Hlayout) in Hread.
    destruct (xs !! Z.to_nat j) as [[k|]|] eqn:Hi; try discriminate.
    injection Hread as ->. split; last done.
    apply lookup_lt_Some in Hi. unfold in_bounds, fits in *. lia.
  Qed.

  Lemma entries_layout t xs i n : layout t xs -> length xs <= i + n ->
    entries t (seq i n) = occupied (drop i xs).
  Proof.
    intros Hl. revert i. induction n as [|n IH]; intros i Hlen.
    { by rewrite (drop_ge xs i ltac:(lia)). }
    rewrite /= entries_cons (read_layout _ _ _ Hl) (IH (S i) ltac:(lia)).
    destruct (xs !! i) as [[key|]|] eqn:Hi.
    - by rewrite (drop_S _ _ _ Hi).
    - by rewrite (drop_S _ _ _ Hi).
    - apply lookup_ge_None in Hi. by rewrite (drop_ge xs i Hi) (drop_ge xs (S i) ltac:(lia)).
  Qed.

  Lemma members_layout t xs : layout t xs -> fits t xs -> members t = occupied xs.
  Proof.
    intros Hl Hfits. apply (entries_layout t xs 0 (Z.to_nat (capacity t)) Hl). unfold fits in Hfits. lia.
  Qed.

  Lemma fill_tail t xs i n : layout t xs -> length xs <= i + n ->
    length (List.filter
      (λ j, match bucket_index t (Z.of_nat j) with EmptyBucket => false | _ => true end)
      (seq i n)) = length xs - i.
  Proof.
    intros [Hidx _]. revert i. induction n as [|n IH]; intros i Hlen.
    { simpl. lia. }
    simpl. rewrite Hidx. destruct (xs !! i) as [[key|]|] eqn:Hi;
      simpl; rewrite (IH (S i) ltac:(lia)).
    - apply lookup_lt_Some in Hi. lia.
    - apply lookup_lt_Some in Hi. lia.
    - apply lookup_ge_None in Hi. lia.
  Qed.

  Lemma fill_layout t xs : layout t xs -> fits t xs -> fill t = Z.of_nat (length xs).
  Proof.
    intros Hl Hfits. unfold fits in Hfits. rewrite /fill /count_buckets /indices.
    by rewrite (fill_tail t xs 0 (Z.to_nat (capacity t)) Hl ltac:(lia)) Nat.sub_0_r.
  Qed.

  Definition view t :=
    (λ i, resident_key <$> row t i) <$> seq 0 (Z.to_nat (fill t)).

  Lemma view_layout t xs : layout t xs -> fits t xs -> view t = xs.
  Proof.
    intros Hl Hfits. rewrite /view (fill_layout _ _ Hl Hfits) Nat2Z.id.
    apply list_eq. intros i. rewrite list_lookup_fmap.
    destruct (decide (i < length xs)) as [Hi|Hi].
    - rewrite (lookup_seq_lt _ _ _ Hi) /= (proj1 (proj2 Hl)).
      destruct (proj2 (lookup_lt_is_Some _ _) Hi) as [[key|] Hkey]; by rewrite Hkey.
    - by rewrite (lookup_seq_ge 0 (length xs) i ltac:(lia)) (lookup_ge_None_2 xs i ltac:(lia)).
  Qed.

  Lemma layout_members t xs : valid_prefix t xs -> NoDup (members t).
  Proof.
    intros [Hl [Hfits Hnodup]].
    by rewrite (members_layout _ _ Hl ltac:(unfold fits; lia)).
  Qed.
End Prefix.
