From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Slices.
From SnakeEyes.CPython Require Import UnicodeSliceBounds.

Local Open Scope Z_scope.

(* These are the actual bounds passed to the data constructors. *)
Definition ul_count s i j := Z.min j (character_count s) - i.
Definition ul_slice s i j := take (Z.to_nat (ul_count s i j)) (drop (Z.to_nat i) s).

Lemma ul_whole_bounds i j n :
  ul_whole i (Z.min j n) n = ((i =? 0) && (n <=? j)).
Proof.
  rewrite /ul_whole. apply Bool.eq_true_iff_eq.
  rewrite !andb_true_iff !bool_decide_eq_true !Z.eqb_eq Z.leb_le. lia.
Qed.

Lemma ul_negative_bounds i j n :
  0 ≤ n -> ul_negative i (Z.min j n) = ((i <? 0) || (j <? 0)).
Proof.
  intros Hn. rewrite /ul_negative. apply Bool.eq_true_iff_eq.
  rewrite !orb_true_iff !bool_decide_eq_true !Z.ltb_lt. lia.
Qed.

Lemma ul_inside i j n :
  ul_negative i j = false -> ul_outside i j n = false -> 0 ≤ i < n ∧ i ≤ j.
Proof.
  rewrite /ul_negative /ul_outside !orb_false_iff !bool_decide_eq_false. lia.
Qed.

Lemma ul_outside_segment s i j :
  ul_outside i (Z.min j (character_count s)) (character_count s) = true ->
  segment s i j = [].
Proof.
  rewrite /ul_outside /character_count orb_true_iff !bool_decide_eq_true.
  intros Houtside. rewrite /segment /high /low.
  have -> : (Nat.max (Nat.min (length s) (Z.to_nat i)) (Nat.min (length s) (Z.to_nat j)) -
    Nat.min (length s) (Z.to_nat i))%nat = 0%nat by lia.
  done.
Qed.

Lemma ul_inside_segment s i j :
  0 ≤ i < character_count s -> i ≤ Z.min j (character_count s) ->
  segment s i j = ul_slice s i j.
Proof.
  rewrite /character_count /ul_slice /ul_count /character_count /segment /high /low.
  intros Hi Hj.
  have Hlow : Nat.min (length s) (Z.to_nat i) = Z.to_nat i by lia.
  rewrite Hlow.
  have -> : (Nat.max (Z.to_nat i) (Nat.min (length s) (Z.to_nat j)) - Z.to_nat i)%nat =
    Z.to_nat (Z.min j (Z.of_nat (length s)) - i) by lia.
  done.
Qed.

Lemma ul_inside_length s i j :
  0 ≤ i < character_count s -> i ≤ Z.min j (character_count s) ->
  character_count (ul_slice s i j) = ul_count s i j.
Proof.
  rewrite /ul_slice /ul_count /character_count length_take length_drop. lia.
Qed.

Section Route.
  Context {W O E : Type}.
  Variable model : text_model W O E.

  (* The pure semantics checks negative bounds first. A whole slice
     has two nonnegative bounds, so the check order agrees on all
     inputs, including the case of an empty source. *)
  Lemma ul_action x s i j :
    substring model x s i j =
      let n := character_count s in
      let hi := Z.min j n in
      if ul_whole i hi n then from_object model x s
      else if ul_negative i hi then failed model StringIndex
      else if ul_outside i hi n then build model []
      else build model (ul_slice s i j).
  Proof.
    rewrite /substring (ul_whole_bounds i j) (ul_negative_bounds i j (character_count s));
      last by rewrite /character_count; lia.
    destruct ((i =? 0) && (character_count s <=? j)) eqn:Hfull.
    - apply andb_true_iff in Hfull as [Hi Hj]. apply Z.eqb_eq in Hi. apply Z.leb_le in Hj.
      have Hgood : ((i <? 0) || (j <? 0)) = false.
      { rewrite orb_false_iff !Z.ltb_ge. rewrite /character_count in Hj. lia. }
      by rewrite Hgood.
    - destruct ((i <? 0) || (j <? 0)) eqn:Hneg; first done.
      destruct (ul_outside i (Z.min j (character_count s)) (character_count s)) eqn:Hout.
      + by rewrite (ul_outside_segment _ _ _ Hout).
      + rewrite -(ul_negative_bounds i j (character_count s)) in Hneg;
          last by rewrite /character_count; lia.
        have [Hi Hj] := ul_inside _ _ _ Hneg Hout.
        by rewrite (ul_inside_segment _ _ _ Hi Hj).
  Qed.
End Route.
