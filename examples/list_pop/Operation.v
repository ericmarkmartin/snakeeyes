From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import tactics.
From SnakeEyes.Runtime Require Import Result Effects Indexed Slices.
From SnakeEyes.Palladium Require Import UpdateTrace.

(* The C client keeps one strong reference between the two operations.
   On a splice error it drops that reference with the error pending.
   Cleanup may change the world. *)
Section Operation.
  Context {W O E : Type}.
  Variable m : slice_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable x : O.
  Variable i : Z.

  Definition read_at : effect W O E :=
    λ w out after, ∃ items, contents (arrays m) ListPayload w x = Some items ∧
      array_read (arrays m) items w i out after.

  Definition remove_at (y : O) : effect W unit E :=
    λ w out after, ∃ mid, list_splice m x i (i + 1)%Z None w out mid ∧
      match out with Returned _ => after = mid | Raised e => release y (Some e) mid after end.

  Definition pop_effect := update_result read_at remove_at.

  Lemma invalid_position w items e after :
    contents (arrays m) ListPayload w x = Some items ->
    array_read (arrays m) items w i (Raised e) after ->
    pop_effect w (Raised e) after.
  Proof.
    intros Hitems Herr. apply update_erase. exists 1. constructor. by exists items.
  Qed.

  Lemma deleted w items y after :
    contents (arrays m) ListPayload w x = Some items -> at_index items i = Some y ->
    list_splice m x i (i+1)%Z None w (Returned tt) after ->
    pop_effect w (Returned y) after.
  Proof.
    intros Hitems Hy Hsplice. apply update_erase. exists 4. eapply UpdateReturned with (mid := w).
    - exists items. split; first done. by constructor.
    - by exists after.
  Qed.

  Lemma rolled_back w items y e mid after :
    contents (arrays m) ListPayload w x = Some items -> at_index items i = Some y ->
    list_splice m x i (i+1)%Z None w (Raised e) mid -> release y (Some e) mid after ->
    pop_effect w (Raised e) after.
  Proof.
    intros Hitems Hy Hsplice Hdrop. apply update_erase. exists 2.
    eapply UpdateFailed with (y := y) (mid := w).
    - exists items. split; first done. by constructor.
    - by exists mid.
  Qed.
End Operation.

Lemma hit_has_successor {O} (items : list O) i y :
  at_index items i = Some y -> (0 <= i ∧ i+1 <= Z.of_nat (length items))%Z.
Proof.
  rewrite /at_index. destruct (i <? 0)%Z eqn:Hi; first discriminate.
  apply Z.ltb_ge in Hi. intros Hget.
  have Hlt : Z.to_nat i < length items by apply nth_error_Some; congruence.
  lia.
Qed.
