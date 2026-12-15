From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage SetRemoval SetStorage SetPrefix LinearSet LinearSearch LinearAdd SetFactory SetFamily FactoryCount.

(* Internal construction of a new table from a finite sequence of
   identities. The input is processed left-to-right. The observable
   membership theorem is independent of bucket order. *)
Section Populate.
  Context `{Countable Id} {limit : Z}.
  Variable common : hash_value limit.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation good w := (valid common target w target).
  Local Notation keys w := (members (table w target)).
  Local Notation add w key := (inserted common w target key).
  Implicit Types (w : state) (xs : list Id) (key y : Id).

  Fixpoint populate w xs :=
    match xs with [] => w | key :: rest => populate (add w key) rest end.

  Lemma populate_valid w xs : good w -> good (populate w xs).
  Proof.
    induction xs as [|key rest IH] in w |- *; first done.
    intros Hvalid. apply IH. exact (proj1 (inserted_members _ _ _ _ key Hvalid)).
  Qed.

  Lemma member_inserted w key y :
    good w -> (y ∈ keys (add w key) <-> y = key \/ y ∈ keys w).
  Proof.
    intros Hvalid. have [_ Hp] := inserted_members _ _ _ _ key Hvalid.
    case_bool_decide as Hhit.
    - rewrite Hp. split; first by right. by intros [->|].
    - by rewrite -Hp elem_of_cons.
  Qed.

  Lemma member_populated w xs y :
    good w -> (y ∈ keys (populate w xs) <-> y ∈ xs \/ y ∈ keys w).
  Proof.
    induction xs as [|key rest IH] in w |- *; intros Hvalid.
    - simpl. rewrite elem_of_nil. tauto.
    - have [Hnext _] := inserted_members _ _ _ _ key Hvalid.
      rewrite /= (IH _ Hnext) (member_inserted _ key _ Hvalid) elem_of_cons. tauto.
  Qed.

  Lemma populated_keys w xs :
    good w -> keys w = [] -> keys (populate w xs) ≡ₚ remove_dups xs.
  Proof.
    intros Hvalid Hempty. apply NoDup_Permutation; [|apply NoDup_remove_dups|].
    - destruct (populate_valid _ xs Hvalid) as [_ [_ [slots Hprefix]]].
      by eapply layout_members.
    - intros y. rewrite (member_populated _ _ _ Hvalid) Hempty elem_of_nil elem_of_remove_dups.
      tauto.
  Qed.

  Lemma unique_bound xs : length (remove_dups xs) <= length xs.
  Proof.
    induction xs as [|key rest IH]; first done.
    simpl. destruct (decide_rel _ _ _); simpl; lia.
  Qed.

  Variable classes : set_classes Id.
  Implicit Types (frozen : bool).
  Local Notation classed frozen w := (classified classes frozen w target).
  Local Notation created w frozen := (allocate classes target w frozen).

  Lemma populate_class w xs frozen :
    classed frozen w -> classed frozen (populate w xs).
  Proof.
    induction xs as [|key rest IH] in w |- *; first done.
    intros Hclass. apply IH. by apply class_after_insert.
  Qed.

  Definition built w frozen xs := populate (created w frozen) xs.

  Lemma built_class w frozen xs :
    accepted classes common target frozen (built w frozen xs) target.
  Proof.
    split; [apply populate_valid, allocated_valid|apply populate_class, allocated_class].
  Qed.

  Lemma built_keys w frozen xs : keys (built w frozen xs) ≡ₚ remove_dups xs.
  Proof. apply populated_keys; [apply allocated_valid|apply allocated_empty]. Qed.

  Lemma built_elements w frozen xs :
    exists ys, elements classes frozen (built w frozen xs) target = Some ys /\
      ys ≡ₚ remove_dups xs.
  Proof.
    exists (keys (built w frozen xs)). split; last apply built_keys.
    apply classified_elements. exact (proj2 (built_class w frozen xs)).
  Qed.

  Lemma built_member w frozen xs y :
    y ∈ keys (built w frozen xs) <-> y ∈ xs.
  Proof. by rewrite (built_keys w frozen xs) elem_of_remove_dups. Qed.

  (* Allocation and rehashing affect only the destination object. *)
  Definition placed before after :=
    ~ fresh target after /\ forall y, target <> y -> heap after !! y = heap before !! y.

  Lemma placed_write before w payload :
    placed before w -> placed before (write w target payload).
  Proof.
    intros [Hused Hother]. rewrite /write.
    destruct (sets w !! target) as [[h p]|]; last by split.
    split.
    - by rewrite /fresh /heap /= lookup_insert_eq.
    - intros y Hne. rewrite /heap /= lookup_insert_ne //. by apply Hother.
  Qed.

  Lemma placed_insert before w key :
    placed before w -> placed before (add w key).
  Proof.
    intros Hused. rewrite /inserted.
    destruct (choice common w target key common) as [slot|]; last done.
    rewrite /updated /finish. destruct (request w target key common slot).
    - by apply placed_write, placed_write.
    - by apply placed_write.
  Qed.

  Lemma placed_populate before w xs :
    placed before w -> placed before (populate w xs).
  Proof.
    induction xs as [|key rest IH] in w |- *; first done.
    intros Hplaced. apply IH. by apply placed_insert.
  Qed.

  Lemma built_placed w frozen xs :
    placed w (built w frozen xs).
  Proof.
    apply placed_populate. split; first apply allocated_used.
    intros y Hne. by rewrite /heap /allocate /= lookup_insert_ne.
  Qed.
End Populate.
