From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Number SequenceStorage HashProbe SetInsertion SetAdd
  SetRemoval SetCells SetPrefix SetPatch.

Section Resident.
  Context `{EqDecision Id} {maximum : Z}.
  Variable common : hash_value maximum.
  Implicit Types (t : hash_table Id) (xs : list (option Id)) (key : Id) (i j : nat).

  Lemma unique_index xs key i j :
    NoDup (occupied xs) -> xs !! i = Some (Some key) -> xs !! j = Some (Some key) -> i = j.
  Proof.
    revert i j. induction xs as [|[k|] xs IH]; intros [|i] [|j] Huniq Hi Hj; try done; simpl in *.
    - injection Hi as ->. apply NoDup_cons in Huniq as [Hfresh _].
      exfalso. apply Hfresh. rewrite occupied_member. by eapply list_elem_of_lookup_2.
    - injection Hj as ->. apply NoDup_cons in Huniq as [Hfresh _].
      exfalso. apply Hfresh. rewrite occupied_member. by eapply list_elem_of_lookup_2.
    - apply NoDup_cons in Huniq as [_ Huniq]. f_equal. by eapply IH.
    - f_equal. by eapply IH.
  Qed.

  Definition locate t key :=
    (λ item, Z.of_nat item.1) <$> list_find (λ cell, cell = Some key) (view t).

  Lemma locate_at t xs key n :
    valid_prefix common t xs -> resident_at t n = Some (n,key) -> locate t key = Some n.
  Proof.
    intros [Hl [Hcap Huniq]] Hread.
    have Hfit : fits t xs by unfold fits; lia.
    have [[Hpos _] Hi] := read_bounds _ _ _ _ _ Hl Hfit Hread.
    have Hfind : list_find (λ cell, cell = Some key) xs = Some (Z.to_nat n,Some key).
    { apply list_find_Some. split; first done. split; first done.
      intros j cell Hj Hlt ->.
      have He := unique_index xs key _ _ Huniq Hi Hj. lia. }
    by rewrite /locate (view_layout _ _ _ Hl Hfit) Hfind /= Z2Nat.id.
  Qed.

  Lemma active_member t xs key :
    valid_prefix common t xs ->
    ((exists value, active_pair t (key,value)) <-> key ∈ members t).
  Proof.
    intros [Hl [Hcap _]].
    rewrite (members_layout _ _ _ Hl ltac:(unfold fits; lia)) occupied_member list_elem_of_lookup.
    split.
    - intros (value & i & entry & Hrow & He).
      rewrite (proj1 (proj2 Hl)) in Hrow.
      destruct (xs !! i) as [[resident|]|] eqn:Hi; try discriminate.
      injection Hrow as <-. injection He as -> ->. by exists i.
    - intros [i Hi]. exists key,i,(HashEntry key (hash_Z common) (Some key)).
      by rewrite (proj1 (proj2 Hl)) Hi.
  Qed.

  Lemma locate_member t xs key :
    valid_prefix common t xs -> key ∈ members t ->
    exists n, locate t key = Some n /\ resident_at t n = Some (n,key).
  Proof.
    intros Hprefix Hkey. have [Hl [Hcap Huniq]] := Hprefix.
    rewrite (members_layout _ _ _ Hl ltac:(unfold fits; lia)) occupied_member list_elem_of_lookup in Hkey.
    destruct Hkey as [i Hi]. exists (Z.of_nat i).
    have Hread : resident_at t (Z.of_nat i) = Some (Z.of_nat i,key).
    { by rewrite (read_layout _ _ _ _ Hl) Hi. }
    split; last done. exact (locate_at _ _ _ _ Hprefix Hread).
  Qed.

  Lemma unlink_valid t xs key n :
    valid_prefix common t xs -> resident_at t n = Some (n,key) ->
    valid_prefix common (unlinked t n) (patch xs (Z.to_nat n) None) /\
      key :: members (unlinked t n) ≡ₚ members t /\ key ∉ members (unlinked t n).
  Proof.
    intros [Hl [Hcap Huniq]] Hread.
    have Hfit : fits t xs by unfold fits; lia.
    have [Hbounds _] := read_bounds _ _ _ _ _ Hl Hfit Hread.
    have [Hl' Hlen] := unlink_layout _ _ _ _ _ Hl Hfit Hread.
    have Hperm := members_unlink _ _ _ (layout_aligned _ _ _ Hl) Hbounds Hread.
    rewrite -(members_layout _ _ _ Hl Hfit) -Hperm NoDup_cons in Huniq.
    split; last by split; [exact Hperm|exact (proj1 Huniq)].
    split; first done. split; first by rewrite Hlen.
    rewrite -(members_layout _ _ _ Hl' ltac:(rewrite /fits Hlen; exact Hfit)).
    exact (proj2 Huniq).
  Qed.

  Lemma next_none t xs finger :
    valid_prefix common t xs -> (next t finger = None <-> members t = []).
  Proof.
    intros Hprefix. have [Hl [Hcap _]] := Hprefix. split.
    - intros Hnone. destruct (members t) as [|key tail] eqn:Hm; first done.
      have Hin : key ∈ members t by rewrite Hm; left.
      destruct (locate_member _ _ _ Hprefix Hin) as (i & _ & Hread).
      have [[Hlo Hhi] _] := read_bounds _ _ _ _ _ Hl ltac:(unfold fits; lia) Hread.
      set j := ((i - finger) mod capacity t)%Z.
      have Hj : in_bounds t j by apply Z.mod_pos_bound; lia.
      have Hindex : ((finger + Z.of_nat (Z.to_nat j)) mod capacity t)%Z = i.
      { unfold in_bounds in Hj. rewrite (Z2Nat.id j ltac:(lia)) /j.
        rewrite (Z.add_mod_idemp_r finger (i - finger) (capacity t) ltac:(lia)).
        replace (finger + (i - finger))%Z with i by lia. apply Z.mod_small. lia. }
      have Hpresent : (i,key) ∈ from_finger t finger.
      { apply list_elem_of_omap. exists (Z.to_nat j).
        split; first exact (SetCells.index_member _ _ Hj). by rewrite Hindex. }
      rewrite /next in Hnone. destruct (from_finger t finger); first by rewrite elem_of_nil in Hpresent.
      discriminate.
    - intros Hempty. destruct (next t finger) as [[i key]|] eqn:Hnext; last done.
      have Hread := next_member _ _ _ _ Hnext.
      destruct (unlink_valid _ _ _ _ Hprefix Hread) as [_ [Hperm _]].
      have Hin : key ∈ members t by rewrite -Hperm; left.
      by rewrite Hempty elem_of_nil in Hin.
  Qed.
End Resident.
