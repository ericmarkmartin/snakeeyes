From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictStorage.

(* Adding and retiring ordinary records that have no independent table
   in the dictionary world. The type and all strong edges stay in the
   common object graph. A retired address cannot be reused. *)
Section Extension.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Implicit Types (w : state) (x y : Id) (d : object_record Id)
    (content : option (object_record Id)).

  Definition external_record w x :=
    payloads (sequence_part w) !! x = None /\ dictionaries w !! x = None.

  Definition set_record w x content :=
    DictionaryWorld
      (SequenceWorld (<[x := content]> (graph w)) (payloads (sequence_part w)))
      (dictionaries w).

  Lemma external_fresh w x :
    consistent (sequence_part w) -> dict_consistent w -> graph w !! x = None ->
    external_record w x.
  Proof.
    intros Hseq Hdict Hfresh. split.
    - destruct (payloads (sequence_part w) !! x) as [[h items]|] eqn:Hx; last done.
      have Hlive := Hseq _ _ _ Hx. rewrite /object_at Hfresh in Hlive. discriminate.
    - destruct (dictionaries w !! x) as [[h xs]|] eqn:Hx; last done.
      have Hlive := proj2 (Hdict _ _ _ Hx). rewrite /object_at Hfresh in Hlive. discriminate.
  Qed.

  Lemma external_set w x content :
    external_record w x -> external_record (set_record w x content) x.
  Proof. done. Qed.

  Lemma preserve_arrays w x content :
    external_record w x -> consistent (sequence_part w) ->
    consistent (sequence_part (set_record w x content)).
  Proof.
    intros [Houtside _] Hseq y h items Hy. simpl in Hy.
    have Hne : x ≠ y by intros ->; rewrite Houtside in Hy; discriminate.
    rewrite /object_at /= lookup_insert_ne //. by apply Hseq.
  Qed.

  Lemma preserve_tables w x content :
    external_record w x -> dict_consistent w ->
    dict_consistent (set_record w x content).
  Proof.
    intros [_ Houtside] Hdict y h xs Hy. simpl in Hy.
    have Hne : x ≠ y by intros ->; rewrite Houtside in Hy; discriminate.
    rewrite /object_at /= lookup_insert_ne //. by apply Hdict.
  Qed.

  Lemma fresh_isolated w x d :
    heap_closed (graph w) -> graph w !! x = None ->
    no_incoming (graph (set_record w x (Some d))) x.
  Proof.
    intros Hclosed Hfresh y src Hne Hy Hedge.
    rewrite /object_at /= lookup_insert_ne // in Hy.
    destruct (proj1 (Hclosed _ _ Hy) x Hedge) as [dst Hdst].
    rewrite /object_at Hfresh in Hdst. discriminate.
  Qed.

  (* Deleting an entry can only remove strong edges, so it cannot
     create an incoming edge to a previously isolated record. *)
  Lemma delete_isolated equal w x y h xs k :
    dictionaries w !! y = Some (h,xs) -> dict_consistent w ->
    no_incoming (graph w) x ->
    no_incoming (graph (put_dictionary w y h (remove_cell equal k xs))) x.
  Proof.
    intros Hy Hdict Hiso z d Hne Hz Hedge. rewrite /object_at /= in Hz.
    destruct (decide (y = z)) as [->|Hother].
    - rewrite lookup_insert_eq in Hz. injection Hz as <-.
      apply (Hiso z _ Hne (proj2 (Hdict _ _ _ Hy))).
      rewrite /strong_edge /class_edge /= !elem_of_app in Hedge *.
      destruct Hedge as [Hc|[Ha|[[Hr|Hr]|Hbad]]]; try tauto.
      right; right; left; left. exact (remove_refs _ _ _ _ Hr).
    - rewrite lookup_insert_ne // in Hz. exact (Hiso _ _ Hne Hz Hedge).
  Qed.
End Extension.
