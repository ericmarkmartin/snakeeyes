From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Number Mutation SetStorage SetRemoval
  LinearSet LinearSearch LinearAdd LinearRemoval SetFactory.

(* A receiver class check guards the mutable operations independently
   of the table layout. Read-only membership accepts both classes. *)
Section Classes.
  Context `{Countable Id} {maximum : Z}.
  Variable classes : set_classes Id.
  Variable common : hash_value maximum.
  Variables target negative empty_error : Id.
  Local Notation linear := (model common target negative empty_error).
  Local Notation good := (valid common target).
  Implicit Types (w : set_world Id) (x key : Id) (frozen : bool).

  Definition accepted frozen w x := good w x /\ classified classes frozen w x.
  Definition family : table_model (set_world Id) Id Id := {|
    table_family := λ kind w x, kind = SetTable /\ exists f, accepted f w x;
    mutable_set := accepted false;
    find_key := find_key linear;
    remove_key := remove_key linear;
    add_key := add_key linear;
    empty_set := empty_set linear;
    pop_key := pop_key linear
  |}.

  Lemma key_preserved action x key w out after :
    key_call family action x key w out after <-> key_call linear action x key w out after.
  Proof.
    split; intros Hrun;
      destruct Hrun as [last Hmiss|v mid last Hhit Hremove|e last Herror].
    all: first [by apply KeyMissing | by apply KeyError |
      by eapply KeyHit; [exact Hhit|destruct action; exact Hremove]].
  Qed.

  Lemma readable w x frozen :
    accepted frozen w x -> table_family family SetTable w x.
  Proof. intros Hx. split; first done. by exists frozen. Qed.

  Lemma immutable w x :
    accepted true w x -> ~ mutable_set family w x.
  Proof.
    intros [_ Hf] [_ Hm]. discriminate (classification_unique _ _ _ _ _ Hf Hm).
  Qed.

  Lemma fresh_class w frozen :
    accepted frozen (allocate classes target w frozen) target.
  Proof. split; [apply allocated_valid|apply allocated_class]. Qed.

  Lemma class_after_write w x frozen p :
    classified classes frozen w x -> classified classes frozen (write w x p) x.
  Proof.
    intros (header & old & Hx & Hcls).
    rewrite /write Hx. exists header,p. split; first apply updated_set. done.
  Qed.

  Lemma class_after_insert w x key frozen :
    classified classes frozen w x -> classified classes frozen (inserted common w x key) x.
  Proof.
    intros Hcls. rewrite /inserted.
    destruct (choice common w x key common) as [slot|]; last done.
    rewrite /updated /finish. destruct (request w x key common slot).
    - by apply class_after_write, class_after_write.
    - by apply class_after_write.
  Qed.

  Lemma accepted_after_insert w x key :
    accepted false w x -> accepted false (inserted common w x key) x.
  Proof.
    intros [Hx Hcls]. split; first exact (proj1 (inserted_members _ _ _ _ key Hx)).
    by apply class_after_insert.
  Qed.

  Lemma accepted_after_discard w x key :
    accepted false w x -> accepted false (discarded w x key) x.
  Proof.
    intros [Hx Hcls]. split; first exact (proj1 (discard_valid _ _ _ _ key Hx)).
    rewrite /discarded. destruct (SetResident.locate (table w x) key); last done.
    by apply class_after_write.
  Qed.

  Lemma accepted_after_clear w x :
    accepted false w x -> accepted false (cleared w x) x.
  Proof.
    intros [Hx Hcls]. split; first exact (proj1 (clear_valid _ _ _ _ Hx)).
    by apply class_after_write.
  Qed.

  Lemma accepted_after_pop w x i key :
    accepted false w x -> next (table w x) (cursor w x) = Some (i,key) ->
    accepted false (removed w x i (i + 1)) x.
  Proof.
    intros [Hx Hcls] Hselected. split; last by apply class_after_write.
    exact (proj1 (proj2 (removal_transfer _ _ _ _ i key _ Hx (next_member _ _ _ _ Hselected)))).
  Qed.
End Classes.
