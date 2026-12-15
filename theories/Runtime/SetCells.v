From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Number HashProbe SetInsertion SetAdd SetRemoval SetStorage.

(* One physical set row per bucket. This property lets a write to one
   row preserve every other bucket's contribution to the object graph. *)
Definition aligned {Id} (t : hash_table Id) :=
  forall i j, bucket_index t (Z.of_nat i) = Occupied j -> i = j.

Definition in_bounds {Id} (t : hash_table Id) i := (0 <= i < capacity t)%Z.

Section Entries.
  Context {Id : Type}.
  Implicit Types (t u : hash_table Id) (key : Id) (xs : list nat).
  Local Notation entry t j := (resident_at t (Z.of_nat j)).

  Definition entries t xs := snd <$> omap (λ j, entry t j) xs.

  Lemma entries_cons t i xs :
    entries t (i :: xs) =
    match entry t i with Some (_,key) => key :: entries t xs | None => entries t xs end.
  Proof. rewrite /entries /=. by destruct (entry t i) as [[j v]|]. Qed.

  Lemma other_entries t u xs :
    (forall i, i ∈ xs -> entry t i = entry u i) ->
    entries t xs = entries u xs.
  Proof.
    induction xs as [|j xs IH]; first done. intros Hother.
    by rewrite !entries_cons (Hother j ltac:(by left))
      (IH ltac:(intros i Hi; apply Hother; by right)).
  Qed.

  Lemma added_entry t u i key xs :
    entry t i = None -> entry u i = Some (Z.of_nat i,key) ->
    (forall j, j ≠ i -> entry t j = entry u j) ->
    NoDup xs -> i ∈ xs -> key :: entries t xs ≡ₚ entries u xs.
  Proof.
    intros Hempty Hfilled Hother. induction xs as [|j xs IH]; first by rewrite elem_of_nil.
    rewrite NoDup_cons elem_of_cons !entries_cons.
    intros [Hfresh Hdistinct] [->|Hin].
    - have Htail : entries t xs = entries u xs.
      { apply other_entries. intros k Hk. apply Hother. by intros ->. }
      rewrite Hempty Hfilled Htail. reflexivity.
    - have Hne : j ≠ i by intros ->.
      rewrite (Hother _ Hne). destruct (entry u j) as [[slot v]|]; last by apply IH.
      etransitivity; first apply perm_swap. apply perm_skip. by apply IH.
  Qed.

  Lemma index_member t i : in_bounds t i -> Z.to_nat i ∈ indices t.
  Proof. rewrite /indices elem_of_seq /in_bounds. lia. Qed.

  Lemma link_other t slot key {maximum} (h : hash_value maximum) j :
    aligned t -> j ≠ Z.to_nat (slot_number slot) ->
    entry t j = entry (linked t slot key h) j.
  Proof.
    intros Hsame Hne. rewrite /resident_at (linked_other t slot key h (Z.of_nat j)
      ltac:(intros He; rewrite -He Nat2Z.id in Hne; contradiction)).
    destruct (bucket_index t (Z.of_nat j)) as [| |k] eqn:Hk; try done.
    rewrite -(Hsame _ _ Hk). by rewrite /linked /= (proj2 (Nat.eqb_neq _ _) Hne).
  Qed.

  Lemma unlink_other t i j :
    aligned t -> j ≠ Z.to_nat i -> entry (unlinked t i) j = entry t j.
  Proof.
    intros Hsame Hne. rewrite /resident_at (unlinked_other t i (Z.of_nat j)
      ltac:(intros He; rewrite -He Nat2Z.id in Hne; contradiction)).
    destruct (bucket_index t (Z.of_nat j)) as [| |k] eqn:Hk; try done.
    rewrite -(Hsame _ _ Hk). by rewrite /unlinked /= (proj2 (Nat.eqb_neq _ _) Hne).
  Qed.

  Lemma members_link t slot key {maximum} (h : hash_value maximum) :
    aligned t -> in_bounds t (slot_number slot) -> available t slot ->
    key :: members t ≡ₚ members (linked t slot key h).
  Proof.
    intros Haligned Hslot Hfree.
    have Hnat : Z.of_nat (Z.to_nat (slot_number slot)) = slot_number slot by unfold in_bounds in Hslot; lia.
    apply (added_entry t (linked t slot key h) (Z.to_nat (slot_number slot)) key (indices t)).
    - rewrite Hnat /resident_at. destruct slot; by rewrite /= Hfree.
    - by rewrite /resident_at Hnat /linked /= Z.eqb_refl Nat.eqb_refl.
    - intros j Hj. by apply link_other.
    - apply NoDup_seq.
    - by apply index_member.
  Qed.

  Lemma members_unlink t i key :
    aligned t -> in_bounds t i -> resident_at t i = Some (i,key) ->
    key :: members (unlinked t i) ≡ₚ members t.
  Proof.
    intros Haligned Hslot Hkey.
    have Hnat : Z.of_nat (Z.to_nat i) = i by unfold in_bounds in Hslot; lia.
    apply (added_entry (unlinked t i) t (Z.to_nat i) key (indices t)).
    - by rewrite Hnat /resident_at (proj1 (unlinked_empty t i)).
    - by rewrite Hnat.
    - intros j Hj. by apply unlink_other.
    - apply NoDup_seq.
    - by apply index_member.
  Qed.
End Entries.
