From Stdlib Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.

Inductive allocation_domain := RawDomain | MemDomain | ObjectDomain.
Inductive request := Uninitialized (size : Z) | Zeroed (count size : Z).

Definition requested r :=
  match r with Uninitialized n => n | Zeroed count n => count * n end.

(* The multiplication is mathematical. The runtime checks the product
   against the signed size limit before entering the allocator. *)
Definition admissible limit r :=
  (match r with
   | Uninitialized n => 0 <= n
   | Zeroed count size => 0 <= count /\ 0 <= size
   end) /\ requested r <= limit.

Section Contents.
  Context {B : Type}.
  Variable zero : B.

  Definition initialized r (data : list B) :=
    Z.of_nat (length data) = requested r /\
    match r with
    | Uninitialized _ => True
    | Zeroed _ _ => data = repeat zero (length data)
    end.

  Definition allocation limit r data :=
    admissible limit r /\ initialized r data.

  Definition prefix_preserved (before after : list B) :=
    let common := Nat.min (length before) (length after) in
    firstn common before = firstn common after.

  Definition resized limit (old : option (list B)) n (data : list B) :=
    0 <= n <= limit /\ Z.of_nat (length data) = n /\
    match old with None => True | Some before => prefix_preserved before data end.

  Lemma calloc_bytes limit count size data :
    allocation limit (Zeroed count size) data ->
    data = repeat zero (Z.to_nat (count * size)).
  Proof. intros [_ [Hlen Hzero]]. simpl in Hlen. now rewrite <- Hlen, Nat2Z.id. Qed.

  Lemma oversized limit req data :
    limit < requested req -> ~allocation limit req data.
  Proof. intros Hbig [[_ Hsmall] _]. lia. Qed.

  Lemma zero_request limit req data :
    requested req = 0 -> allocation limit req data -> data = [].
  Proof. intros Hsize [_ [Hlen _]]. destruct data; simpl in *; [reflexivity|lia]. Qed.

  Lemma resize_null limit n data :
    resized limit None n data <-> allocation limit (Uninitialized n) data.
  Proof. unfold resized, allocation, admissible, initialized. simpl. tauto. Qed.

  Lemma resized_smaller limit before n data :
    resized limit (Some before) n data ->
    n <= Z.of_nat (length before) -> data = firstn (Z.to_nat n) before.
  Proof.
    intros [_ [Hlen Hprefix]] Hle. unfold prefix_preserved in Hprefix.
    rewrite Nat.min_r in Hprefix by lia. rewrite firstn_all in Hprefix.
    now rewrite <- Hlen, Nat2Z.id.
  Qed.

  Lemma resized_larger limit before n data :
    resized limit (Some before) n data ->
    Z.of_nat (length before) <= n ->
    exists tail, data = before ++ tail /\ Z.of_nat (length tail) = n - Z.of_nat (length before).
  Proof.
    intros [_ [Hlen Hprefix]] Hle. unfold prefix_preserved in Hprefix.
    rewrite Nat.min_l in Hprefix by lia. rewrite firstn_all in Hprefix.
    exists (skipn (length before) data). split.
    - rewrite <- (firstn_skipn (length before) data) at 1. now rewrite <- Hprefix.
    - rewrite length_skipn. lia.
  Qed.
End Contents.
