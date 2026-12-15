From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.

Section Copies.
  Context {O : Type}.
  Implicit Types (items : list O).

  Fixpoint copies (count : nat) items :=
    match count with 0 => [] | S rest => items ++ copies rest items end.

  Definition repeat_items (n : Z) items := copies (Z.to_nat n) items.

  Lemma negative_repeat n items :
    (n <= 0)%Z -> repeat_items n items = [].
  Proof. intros Hn. have Hzero : Z.to_nat n = 0 by lia. by rewrite /repeat_items Hzero. Qed.

  Lemma copies_length count items :
    length (copies count items) = count * length items.
  Proof. induction count; first done. by rewrite /= length_app IHcount. Qed.

  Lemma repeat_size n items :
    Z.of_nat (length (repeat_items n items)) = (Z.max n 0 * Z.of_nat (length items))%Z.
  Proof. rewrite /repeat_items copies_length Nat2Z.inj_mul. f_equal. lia. Qed.

  Lemma repeat_member n items x :
    x ∈ repeat_items n items <-> (0 < n)%Z /\ x ∈ items.
  Proof.
    rewrite /repeat_items. destruct (Z.to_nat n) as [|count] eqn:Hn.
    - rewrite /= elem_of_nil. have Hbad : ¬ (0 < n)%Z by lia. tauto.
    - have Hpos : (0 < n)%Z by lia. split.
      + intros Hx. split; first done. clear Hn. induction count as [|k IH].
        * by rewrite /= app_nil_r in Hx.
        * rewrite /= elem_of_app in Hx. by destruct Hx as [H|H]; [done|apply IH].
      + intros [_ Hx]. apply elem_of_app. by left.
  Qed.

  Lemma copies_lookup count block i items :
    block < count -> i < length items ->
    nth_error (copies count items) (block * length items + i) = nth_error items i.
  Proof.
    revert count. induction block as [|block IH]; intros [|count] Hblock Hi; try lia.
    - simpl. by rewrite nth_error_app1.
    - simpl. rewrite nth_error_app2; first lia.
      replace (length items + block * length items + i - length items)
        with (block * length items + i) by lia. apply IH; lia.
  Qed.

  Lemma repeat_at_index n block i items value :
    (0 <= block < n)%Z -> at_index items i = Some value ->
    at_index (repeat_items n items) (block * Z.of_nat (length items) + i) = Some value.
  Proof.
    intros Hblock. rewrite /at_index. destruct (i <? 0)%Z eqn:Hi; first discriminate.
    apply Z.ltb_ge in Hi. intros Hitem.
    have Hbound : Z.to_nat i < length items by apply nth_error_Some; congruence.
    rewrite (proj2 (Z.ltb_ge _ _)); first nia.
    rewrite Z2Nat.inj_add; [nia|lia|]. rewrite Z2Nat.inj_mul; [lia|lia|].
    rewrite Nat2Z.id /repeat_items copies_lookup; [lia|done|done].
  Qed.
End Copies.
