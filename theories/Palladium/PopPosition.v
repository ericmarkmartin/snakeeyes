From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Slices.
From SnakeEyes.Palladium Require Import ListPop.
Require SnakeEyes.Runtime.SliceIndices.

(* A selected occurrence, even when the same identity also appears in
   the prefix or suffix. The replacement is empty and the removed
   segment is the singleton witnessing exactly one retired edge. *)
Section Position.
  Context {Id : Type}.
  Variable pre : list Id.
  Variable y : Id.
  Variable post : list Id.
  Local Notation items := (pre ++ y :: post).
  Local Notation i := (Z.of_nat (length pre)).

  Lemma position_index : at_index items i = Some y.
  Proof.
    unfold at_index. destruct (i <? 0)%Z eqn:Hneg.
    - apply Z.ltb_lt in Hneg. lia.
    - by rewrite Nat2Z.id nth_error_app2 // Nat.sub_diag.
  Qed.

  Lemma position_relative n :
    pop_index (length items) n = i <->
    n = i ∨ n = (- Z.of_nat (S (length post)))%Z.
  Proof.
    rewrite /pop_index /SliceIndices.offset length_app length_cons.
    destruct (n <? 0)%Z eqn:H; [apply Z.ltb_lt in H|apply Z.ltb_ge in H]; lia.
  Qed.

  Lemma position_splice :
    segment items i (i+1) = [y] ∧ splice items i (i+1) [] = pre ++ post.
  Proof.
    have Hlow : low items i = length pre by rewrite /low length_app length_cons; lia.
    have Hhigh : high items i (i+1) = S (length pre)
      by rewrite /high /low length_app length_cons; lia.
    rewrite /segment /splice Hlow Hhigh take_app_length !drop_app_ge; try lia.
    by rewrite Nat.sub_diag !Nat.sub_succ_l // !Nat.sub_diag.
  Qed.

  Lemma remove_position : without_item items i = pre ++ post.
  Proof. exact (proj2 position_splice). Qed.
End Position.
