From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Number SequenceStorage HashProbe SetInsertion SetAdd
  SetRemoval SetCells SetPrefix.

Section Choice.
  Context `{EqDecision Id}.
  Implicit Types (xs tail : list (option Id)) (i : nat) (key : Id) (saved : option Z).

  Definition place i saved :=
    match saved with None => Unused (Z.of_nat i) | Some j => Reuse j end.

  Fixpoint choose key i tail saved : option set_slot :=
    match tail with
    | [] => Some (place i saved)
    | None :: rest => choose key (S i) rest (Some (Z.of_nat i))
    | Some resident :: rest =>
        if bool_decide (resident = key) then None else choose key (S i) rest saved
    end.

  Lemma choose_member key i xs saved :
    choose key i xs saved = None <-> key ∈ occupied xs.
  Proof.
    revert i saved. induction xs as [|[resident|] rest IH]; intros i saved; simpl.
    - by rewrite elem_of_nil.
    - rewrite elem_of_cons. case_bool_decide as He; [by subst; intuition|].
      rewrite IH. split; [by right|intros [He'|?]; congruence].
    - apply IH.
  Qed.

  Definition deleted xs j := (0 <= j)%Z /\ xs !! Z.to_nat j = Some None.

  Definition position xs i tail saved :=
    i <= length xs /\ drop i xs = tail /\
    match saved with None => True | Some j => deleted xs j end.

  Lemma begin_at xs : position xs 0 xs None.
  Proof. rewrite /position. split; [lia|done]. Qed.

  Lemma peek xs i cell tail saved :
    position xs i (cell :: tail) saved -> xs !! i = Some cell.
  Proof.
    intros [_ [Hrest _]]. rewrite -(Nat.add_0_r i) -lookup_drop Hrest. done.
  Qed.

  Lemma advance_at xs i cell tail saved :
    position xs i (cell :: tail) saved ->
    position xs (S i) tail (match cell with Some _ => saved | None => Some (Z.of_nat i) end).
  Proof.
    intros Hpos. have Hi := peek _ _ _ _ _ Hpos.
    destruct Hpos as [_ [Htail Hsaved]]. rewrite (drop_S _ _ _ Hi) in Htail.
    injection Htail as Htail. split; first exact (lookup_lt_Some _ _ _ Hi).
    split; first done. destruct cell; first done.
    rewrite /deleted Nat2Z.id. split; [lia|done].
  Qed.

  Lemma finish_at xs i saved :
    position xs i [] saved -> i = length xs.
  Proof.
    intros [Hle [Hdrop _]]. have H := f_equal (@length _) Hdrop.
    rewrite length_drop /= in H. lia.
  Qed.

  Definition destination xs slot :=
    match slot with
    | Unused j => j = Z.of_nat (length xs)
    | Reuse j => deleted xs j
    end.

  Lemma choice_at xs key i tail saved slot :
    position xs i tail saved -> choose key i tail saved = Some slot -> destination xs slot.
  Proof.
    revert i saved. induction tail as [|[resident|] tail IH]; intros i saved Hpos; simpl.
    - intros [= <-]. rewrite (finish_at _ _ _ Hpos). destruct saved; [exact (proj2 (proj2 Hpos))|done].
    - case_bool_decide; first discriminate. exact (IH _ _ (advance_at _ _ _ _ _ Hpos)).
    - exact (IH _ _ (advance_at _ _ _ _ _ Hpos)).
  Qed.

  Lemma slot_chosen xs key slot :
    choose key 0 xs None = Some slot -> destination xs slot /\ key ∉ occupied xs.
  Proof.
    intros Hslot. split; first exact (choice_at _ _ _ _ _ _ (begin_at _) Hslot).
    rewrite -(choose_member key 0 xs None) Hslot. done.
  Qed.
End Choice.
