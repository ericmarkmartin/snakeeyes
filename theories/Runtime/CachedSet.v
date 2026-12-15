From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage HashProbe SetAdd SetRemoval SetStorage SetPrefix LinearSet SetFactory.

(* Clean copies transfer the cached hash along with each resident key.
   A set source may have colliding hashes and deleted buckets. *)
Definition cache (Id : Type) := list (Id * Z).

Section Cache.
  Context {Id : Type}.
  Implicit Types (t : hash_table Id) (xs : cache Id) (i : nat).

  Definition cached_row t i :=
    match bucket_index t (Z.of_nat i) with
    | Occupied index => (λ r, (resident_key r,saved_hash r)) <$> row t index
    | _ => None
    end.

  Definition saved t := omap (cached_row t) (indices t).

  Lemma saved_keys t : fst <$> saved t = members t.
  Proof.
    unfold saved, members. generalize (indices t). intros js.
    induction js as [|i rest IH]; first done.
    rewrite /= /cached_row /resident_at.
    destruct (bucket_index t (Z.of_nat i)) as [| |j]; try done.
    destruct (row t j) as [r|]; simpl; [f_equal; exact IH|exact IH].
  Qed.

  (* A logical backend can choose its own layout. This one compacts
     resident rows into a prefix and leaves a spare bucket. The order
     of its buckets is not part of the public collection contract. *)
  Definition space xs := Z.of_nat (8 + 2 * length xs).
  Definition compact_index xs n :=
    if (n <? 0)%Z then EmptyBucket else
      let j := Z.to_nat n in
      match xs !! j with Some _ => Occupied j | None => EmptyBucket end.
  Definition compact_row xs i :=
    (λ kv : Id * Z, HashEntry kv.1 kv.2 (Some kv.1)) <$> (xs !! i).
  Definition compact xs := HashTable 0 (space xs) (compact_index xs) (compact_row xs).
  Definition unpack xs := SetPayload (compact xs) 0.

  Lemma index_at xs i :
    bucket_index (compact xs) (Z.of_nat i) =
    match xs !! i with Some _ => Occupied i | None => EmptyBucket end.
  Proof.
    rewrite /compact /= /compact_index Nat2Z.id (proj2 (Z.ltb_ge (Z.of_nat i) 0) ltac:(lia)). done.
  Qed.

  Lemma compact_at xs i : cached_row (compact xs) i = xs !! i.
  Proof.
    rewrite /cached_row index_at. destruct (xs !! i) as [[key h]|] eqn:Hi; last done.
    by rewrite /compact /= /compact_row Hi.
  Qed.

  Lemma cache_tail xs i n :
    length xs <= i + n -> omap (cached_row (compact xs)) (seq i n) = drop i xs.
  Proof.
    revert i. induction n as [|n IH]; intros i Hlen.
    { by rewrite (drop_ge xs i ltac:(lia)). }
    change (match cached_row (compact xs) i with
    | Some item => item :: omap (cached_row (compact xs)) (seq (S i) n)
    | None => omap (cached_row (compact xs)) (seq (S i) n)
    end = drop i xs).
    rewrite compact_at (IH (S i) ltac:(lia)).
    destruct (xs !! i) as [item|] eqn:Hi.
    - by rewrite (drop_S _ _ _ Hi).
    - apply lookup_ge_None in Hi. by rewrite (drop_ge xs i Hi) (drop_ge xs (S i) ltac:(lia)).
  Qed.

  Lemma unpack_saved xs : saved (buckets (unpack xs)) = xs.
  Proof.
    apply (cache_tail xs 0 (Z.to_nat (space xs))). unfold space. lia.
  Qed.

  Lemma unpack_values xs : values (unpack xs) = fst <$> xs.
  Proof. by rewrite /values -saved_keys unpack_saved. Qed.

  Lemma compact_fill xs (test : index_entry -> bool) :
    test EmptyBucket = false -> (forall i, test (Occupied i) = true) ->
    count_buckets test (compact xs) = Z.of_nat (length xs).
  Proof.
    intros Hfree Hused.
    have Htail : forall i n, length xs <= i+n ->
      length (List.filter (λ j, test (bucket_index (compact xs) (Z.of_nat j))) (seq i n)) =
      length xs - i.
    { intros i n. revert i. induction n as [|n IH]; intros i Hlen; first by simpl; lia.
      cbn [seq List.filter]. rewrite index_at. destruct (xs !! i) as [item|] eqn:Hi.
      - rewrite Hused. cbn [length]. rewrite (IH (S i) ltac:(lia)). apply lookup_lt_Some in Hi. lia.
      - rewrite Hfree (IH (S i) ltac:(lia)). apply lookup_ge_None in Hi. lia. }
    have Hbound : length xs <= 0 + Z.to_nat (space xs) by unfold space; lia.
    by rewrite /count_buckets /indices (Htail _ _ Hbound) Nat.sub_0_r.
  Qed.

  Lemma compact_clean xs :
    used (compact xs) = Z.of_nat (length xs) /\
    fill (compact xs) = used (compact xs) /\
    (fill (compact xs) < capacity (compact xs))%Z.
  Proof.
    have Hu : used (compact xs) = Z.of_nat (length xs) by apply compact_fill.
    have Hf : fill (compact xs) = Z.of_nat (length xs) by apply compact_fill.
    rewrite Hu Hf. split; first done. split; first done. unfold compact, space. simpl. lia.
  Qed.

  Lemma cached_identity t :
    values (unpack (saved t)) = members t.
  Proof. by rewrite unpack_values saved_keys. Qed.
End Cache.


Section Uniform.
  Context {Id : Type} {maximum : Z}.
  Variable common : hash_value maximum.
  Implicit Types (t : hash_table Id) (xs : cache Id) (slots : list (option Id)).

  Definition uniform xs := forall kv, kv ∈ xs -> kv.2 = hash_Z common.

  Lemma prefix_uniform t slots :
    valid_prefix common t slots -> uniform (saved t).
  Proof.
    intros [[Hidx [Hrow _]] _] kv. rewrite /saved. generalize (indices t).
    intros indices. induction indices as [|i js IH]; first by rewrite elem_of_nil.
    have Hentry : cached_row t i = record_at common (slots !! i) ≫=
        (λ row, Some (resident_key row,saved_hash row)).
    { rewrite /cached_row Hidx. destruct (slots !! i) as [[key|]|] eqn:Hi; try done.
      by rewrite /= Hrow Hi. }
    cbn [omap list_omap]. rewrite Hentry.
    destruct (slots !! i) as [[key|]|]; try exact IH.
    simpl. rewrite elem_of_cons. by intros [->|H]; last apply IH.
  Qed.

  Lemma compact_prefix xs :
    uniform xs -> NoDup (fst <$> xs) ->
    valid_prefix common (compact xs) (Some <$> (fst <$> xs)).
  Proof.
    intros Hsame Hunique. split.
    - split; last split.
      + intros i. rewrite index_at !list_lookup_fmap.
        destruct (xs !! i) as [[key h]|] eqn:Hi; rewrite ?Hi; done.
      + intros i. rewrite !list_lookup_fmap /compact /= /compact_row.
        destruct (xs !! i) as [[key h]|] eqn:Hi; rewrite ?Hi; last done.
        have Hin : (key,h) ∈ xs by eapply list_elem_of_lookup_2.
        have He := Hsame _ Hin.
        change (h = hash_Z common) in He. by subst h.
      + intros n Hneg. by rewrite /compact /= /compact_index (proj2 (Z.ltb_lt _ _) Hneg).
    - rewrite occupied_full !length_fmap. split; last done.
      change (Z.of_nat (length xs) < space xs)%Z. unfold space. lia.
  Qed.
End Uniform.
