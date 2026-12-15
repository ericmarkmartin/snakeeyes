From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Number SetRemoval SetStorage SetResident LinearSet
  LinearSearch LinearAdd LinearRemoval.

Section Singleton.
  Context `{Countable Id} {maximum : Z}.
  Variable common : hash_value maximum.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation good := (valid common target).
  Implicit Types (w : state) (x key : Id).

  Lemma singleton_add w x key :
    good w x -> members (table w x) = [] ->
    good (inserted common w x key) x /\ members (table (inserted common w x key) x) = [key].
  Proof.
    intros Hgood Hempty. destruct (inserted_members _ _ _ _ key Hgood) as [Hvalid Hchange].
    split; first done. apply Permutation_length_1_inv.
    have Hnone : key ∉ ([] : list Id) by intros Hbad; inversion Hbad.
    rewrite Hempty (bool_decide_false _ Hnone) in Hchange.
    exact Hchange.
  Qed.

  Lemma singleton_duplicate w x key :
    good w x -> members (table w x) = [key] -> inserted common w x key = w.
  Proof.
    intros Hgood Hone. rewrite /inserted.
    have Hin : key ∈ members (table w x) by rewrite Hone; left.
    by rewrite (proj2 (choice_member common target w x key Hgood) Hin).
  Qed.

  Lemma singleton_remove w x key i n :
    good w x -> members (table w x) = [key] -> resident_at (table w x) i = Some (i,key) ->
    good (removed w x i n) x /\ members (table (removed w x i n) x) = [].
  Proof.
    intros Hgood Hone Hread.
    destruct (removal_transfer _ _ _ _ i key n Hgood Hread) as [Hperm [Hvalid _]].
    split; first done.
    change (members (table w x) ≡ₚ key :: members (unlinked (table w x) i)) in Hperm.
    rewrite Hone in Hperm.
    apply Permutation_length_1_inv in Hperm. injection Hperm as Hgone.
    by rewrite /removed /table (written _ _ _ (proj1 (proj2 Hgood))).
  Qed.

  Lemma singleton_discard w x key :
    good w x -> members (table w x) = [key] ->
    good (discarded w x key) x /\ members (table (discarded w x key) x) = [].
  Proof.
    intros Hgood Hone. have [_ [_ [xs Hprefix]]] := Hgood.
    have Hin : key ∈ members (table w x) by rewrite Hone; left.
    destruct (locate_member _ _ _ _ Hprefix Hin) as (i & Hindex & Hread).
    rewrite /discarded Hindex. exact (singleton_remove _ _ _ _ _ Hgood Hone Hread).
  Qed.

  (* Even with tombstones, a saved cursor can only select the one
     resident. The next pop necessarily reaches the empty branch. *)
  Lemma singleton_pop w x key :
    good w x -> members (table w x) = [key] ->
    exists i, next (table w x) (cursor w x) = Some (i,key) /\
      good (removed w x i (i + 1)) x /\ members (table (removed w x i (i + 1)) x) = [].
  Proof.
    intros Hgood Hone. have [_ [_ [xs Hprefix]]] := Hgood.
    destruct (next (table w x) (cursor w x)) as [[i v]|] eqn:Hnext.
    - have Hread := next_member _ _ _ _ Hnext.
      have [_ [Hperm _]] := unlink_valid _ _ _ _ _ Hprefix Hread.
      rewrite Hone in Hperm.
      have Heq := Permutation_length_1_inv (Permutation_sym Hperm).
      injection Heq as -> _. exists i. split; first done.
      exact (singleton_remove _ _ _ _ _ Hgood Hone Hread).
    - apply (next_none _ _ _ _ Hprefix) in Hnext. congruence.
  Qed.
End Singleton.
