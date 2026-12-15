From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Number SequenceStorage HashProbe SetInsertion SetAdd
  SetRemoval SetCells SetPrefix SetChoice.

(* A write either extends the prefix by a single bucket, reuses a
   known tombstone, or replaces a resident by a tombstone. *)
Section Patches.
  Context {Id : Type} {maximum : Z}.
  Variable common : hash_value maximum.
  Implicit Types (t : hash_table Id) (xs : list (option Id)) (i : nat) (cell : option Id).

  Definition patch xs i cell :=
    if Nat.eqb i (length xs) then xs ++ [cell] else <[i:=cell]> xs.

  Lemma patch_lookup xs i cell j :
    i <= length xs ->
    patch xs i cell !! j = if Nat.eqb j i then Some cell else xs !! j.
  Proof.
    intros Hle. unfold patch. destruct (Nat.eqb_spec i (length xs)) as [->|Hne].
    - destruct (Nat.eqb_spec j (length xs)) as [->|Hne].
      + by rewrite (lookup_app_r xs [cell] (length xs) ltac:(lia)) Nat.sub_diag.
      + destruct (decide (j < length xs)) as [Hlt|Hlt]; first by rewrite lookup_app_l.
        by rewrite (lookup_ge_None_2 (xs ++ [cell]) j ltac:(rewrite length_app /=; lia)) (lookup_ge_None_2 xs j ltac:(lia)).
    - rewrite list_lookup_insert. destruct (Nat.eqb_spec j i); case_decide; try done; lia.
  Qed.

  Lemma inside xs slot :
    destination xs slot -> (0 <= slot_number slot <= Z.of_nat (length xs))%Z.
  Proof.
    destruct slot as [j|j]; simpl.
    - intros ->. lia.
    - intros [Hpos Hi]. apply lookup_lt_Some in Hi. lia.
  Qed.

  Lemma destination_free t xs slot :
    valid_prefix common t xs -> destination xs slot ->
    in_bounds t (slot_number slot) /\ available t slot.
  Proof.
    intros [[Hidx _] [Hcap _]] Hdest.
    have Hin := inside _ _ Hdest. split; first by unfold in_bounds; lia.
    destruct slot as [j|j]; simpl.
    - simpl in Hdest. by rewrite Hdest Hidx (lookup_ge_None_2 xs (length xs) ltac:(lia)).
    - destruct Hdest as [Hpos Hi].
      by rewrite -(Z2Nat.id j Hpos) Hidx Hi.
  Qed.

  Definition install xs slot key := patch xs (Z.to_nat (slot_number slot)) (Some key).

  Lemma link_layout t xs slot key :
    layout common t xs -> destination xs slot ->
    layout common (linked t slot key common) (install xs slot key).
  Proof.
    intros [Hidx [Hrow Hneg]] Hdest. have Hin := inside _ _ Hdest.
    rewrite /layout /linked /install /=. set j := slot_number slot. change (0 <= j <= Z.of_nat (length xs))%Z in Hin.
    have Hj : Z.to_nat j <= length xs by lia.
    split; last split.
    - intros i. rewrite patch_lookup // Hidx.
      destruct (Z.eqb_spec (Z.of_nat i) j); destruct (Nat.eqb_spec i (Z.to_nat j)); try lia; try done.
      by subst i.
    - intros i. rewrite patch_lookup // Hrow. by destruct (Nat.eqb i (Z.to_nat j)).
    - intros n Hn. rewrite Hneg //. destruct (Z.eqb_spec n j); [lia|done].
  Qed.

  Lemma install_length xs slot key :
    destination xs slot -> length (install xs slot key) =
      match slot with Unused _ => S (length xs) | Reuse _ => length xs end.
  Proof.
    rewrite /install /patch. destruct slot as [j|j]; simpl.
    - intros ->. rewrite Nat2Z.id Nat.eqb_refl length_app /=. lia.
    - intros [_ Hi]. apply lookup_lt_Some in Hi.
      by rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Hi)) length_insert.
  Qed.

  Lemma unlink_layout t xs j key :
    layout common t xs -> fits t xs -> resident_at t j = Some (j,key) ->
    layout common (unlinked t j) (patch xs (Z.to_nat j) None) /\
    length (patch xs (Z.to_nat j) None) = length xs.
  Proof.
    intros Hlayout Hfit Hread.
    destruct (read_bounds common _ _ _ _ Hlayout Hfit Hread) as [[Hpos _] Hj].
    apply lookup_lt_Some in Hj. destruct Hlayout as [Hidx [Hrow Hneg]].
    split; last by rewrite /patch (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Hj)) length_insert.
    rewrite /layout /unlinked /=. split; last split.
    - intros i. rewrite (patch_lookup _ _ _ _ (Nat.lt_le_incl _ _ Hj)) Hidx.
      destruct (Z.eqb_spec (Z.of_nat i) j); destruct (Nat.eqb_spec i (Z.to_nat j)); try lia; done.
    - intros i. rewrite (patch_lookup _ _ _ _ (Nat.lt_le_incl _ _ Hj)) Hrow.
      by destruct (Nat.eqb i (Z.to_nat j)).
    - intros n Hn. rewrite Hneg //. destruct (Z.eqb_spec n j); [lia|done].
  Qed.
End Patches.
