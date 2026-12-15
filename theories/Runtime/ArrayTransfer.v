From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage
  SequenceProducts.
Import ListNotations.
Local Open Scope nat_scope.

Section Slots.
  Context {Id : Type}.
  Implicit Types (xs : list Id).

  Definition partial xs n := (Some <$> xs) ++ repeat None n.
  Definition offset xs := Z.of_nat (length xs).

  Lemma begin_slots xs : vacant (offset xs) = partial ([] : list Id) (length xs).
  Proof. by rewrite /vacant /offset Nat2Z.id. Qed.

  Lemma end_slots xs : partial xs 0 = Some <$> xs.
  Proof. by rewrite /partial /= app_nil_r. Qed.

  Lemma vacant_at xs n :
    at_index (partial xs (S n)) (offset xs) = Some None.
  Proof.
    rewrite /at_index /offset (proj2 (Z.ltb_ge _ _) (Nat2Z.is_nonneg _)) Nat2Z.id.
    rewrite /partial nth_error_app2; first by rewrite length_fmap; lia.
    by rewrite length_fmap Nat.sub_diag.
  Qed.

  Lemma advance xs n x :
    replace_at (partial xs (S n)) (offset xs) (Some x) = partial (xs ++ [x]) n.
  Proof.
    rewrite /replace_at /offset Nat2Z.id /partial firstn_app skipn_app !length_fmap.
    have Hfirst : firstn (length xs) (Some <$> xs) = Some <$> xs.
    { rewrite -{1}(length_fmap Some xs). apply firstn_all. }
    rewrite Hfirst (skipn_all2 (Some <$> xs)); first by rewrite length_fmap; lia.
    replace (S (length xs) - length xs) with 1 by lia.
    by rewrite Nat.sub_diag /= app_nil_r fmap_app -app_assoc.
  Qed.

  Lemma complete_only_at_end xs n :
    initialized (partial xs n) = if n is 0 then Some xs else None.
  Proof.
    destruct n; first by rewrite end_slots initialized_full.
    induction xs as [|x xs IH]; first done. by rewrite /partial /= in IH *; rewrite IH.
  Qed.
End Slots.

Section Transfer.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable w : sequence_world Id.
  Variable y : Id.
  Variable k : array_kind.
  Local Notation header := (fresh_header effects k).
  Local Notation m := (storage_construction effects).

  Definition staged xs n := put_payload w y header (PrivateSlots k (partial xs n)).

  (* Each step consumes the next item into the first vacant slot of a
     fresh builder. Empty inputs have no stores and publish directly. *)
  Fixpoint writes (xs rest : list Id) : Prop :=
    match rest with
    | [] => True
    | x :: tail =>
        fill m k y (partial xs (S (length tail))) (offset xs) x
          (staged xs (S (length tail))) (partial (xs ++ [x]) (length tail))
          (Returned tt) (staged (xs ++ [x]) (length tail)) /\
        writes (xs ++ [x]) tail
    end.

  Record transferred xs : Prop := Transferred {
    fresh : sequence_heap w !! y = None;
    allocated : create m k (offset xs) w (Returned y) (staged [] (length xs));
    filled : writes [] xs;
    exposes : storage_contents k (copied effects w k y xs) y = Some xs
  }.

  Lemma hidden xs n :
    storage_contents k (staged xs (S n)) y = None.
  Proof.
    rewrite /storage_contents /staged /= lookup_insert_eq.
    destruct k; exact (complete_only_at_end xs (S n)).
  Qed.

  Lemma exposed xs :
    storage_contents k (staged xs 0) y = Some xs.
  Proof.
    rewrite /storage_contents /staged /= lookup_insert_eq.
    destruct k; exact (complete_only_at_end xs 0).
  Qed.

  Lemma preserves xs old :
    transferred xs -> live (sequence_heap w) old ->
    sequence_heap (copied effects w k y xs) !! old = sequence_heap w !! old /\
    payloads (copied effects w k y xs) !! old = payloads w !! old.
  Proof.
    intros [Hfresh _ _ _] [row Hrow].
    have Hne : y ≠ old by intros ->; rewrite /object_at Hfresh in Hrow.
    by rewrite /copied /= !lookup_insert_ne.
  Qed.
End Transfer.
