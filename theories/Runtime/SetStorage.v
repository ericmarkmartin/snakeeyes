From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage DictStorage HashProbe SetRemoval.

(* Set, dictionary, and sequence storage share the same object graph.
   The set table stores its saved pop position separately from the
   resident keys, including when the table is empty. *)
Record set_payload (Id : Type) := SetPayload {
  buckets : hash_table Id;
  pop_start : Z
}.
Arguments SetPayload {Id} _ _.
Arguments buckets {Id} _.
Arguments pop_start {Id} _.

Definition set_entry Id := (sequence_header Id * set_payload Id)%type.
Definition values {Id} (payload : set_payload Id) := members (buckets payload).
Definition fresh_set {Id} : set_payload Id := SetPayload (empty_table 0) 0.

Record set_world (Id : Type) `{Countable Id} := SetWorld {
  mapping : dictionary_world Id;
  sets : gmap Id (set_entry Id)
}.
Arguments set_world _ {_ _}.
Arguments SetWorld {Id _ _} _ _.
Arguments mapping {Id _ _} _.
Arguments sets {Id _ _} _.

Section Storage.
  Context `{Countable Id}.
  Implicit Types (w : set_world Id) (x : Id) (header : sequence_header Id) (payload : set_payload Id).
  Local Notation seq w := (sequence_part (mapping w)).
  Local Notation heap w := (sequence_heap (seq w)).

  Definition set_record header payload :=
    ObjectRecord (sequence_class header) Ordinary (sequence_attributes header)
      (values payload ++ sequence_extras header).

  Lemma set_record_edges header payload :
    set_record header payload = sequence_record header (Published ListPayload (values payload)).
  Proof. by rewrite /sequence_record /= occupied_full. Qed.

  Definition set_consistent w :=
    forall x header payload, sets w !! x = Some (header,payload) ->
      payloads (seq w) !! x = None /\ dictionaries (mapping w) !! x = None /\
        object_at (heap w) x (set_record header payload).

  Definition stored_set w x := snd <$> (sets w !! x).
  Definition stored_keys w x := values <$> stored_set w x.

  Definition put_set w x header payload :=
    SetWorld (DictionaryWorld
      (SequenceWorld (<[x := Some (set_record header payload)]> (heap w)) (payloads (seq w)))
      (dictionaries (mapping w)))
      (<[x := (header,payload)]> (sets w)).

  Lemma updated_set w x header payload :
    sets (put_set w x header payload) !! x = Some (header,payload).
  Proof. by rewrite /= lookup_insert_eq. Qed.

  Lemma updated_keys w x header payload :
    stored_keys (put_set w x header payload) x = Some (values payload).
  Proof. by rewrite /stored_keys /stored_set updated_set. Qed.

  Lemma update_set_consistent w x header payload :
    set_consistent w -> payloads (seq w) !! x = None -> dictionaries (mapping w) !! x = None ->
    set_consistent (put_set w x header payload).
  Proof.
    intros Hsets Hseq Hdict y hdr p. simpl. destruct (decide (x = y)) as [->|Hne].
    - rewrite lookup_insert_eq. intros [= <- <-]. by rewrite /object_at lookup_insert_eq.
    - rewrite lookup_insert_ne //. intros Hy. rewrite /object_at lookup_insert_ne //.
      exact (Hsets _ _ _ Hy).
  Qed.

  Lemma update_preserves_sequences w x header payload :
    consistent (seq w) -> payloads (seq w) !! x = None ->
    consistent (sequence_part (mapping (put_set w x header payload))).
  Proof.
    intros Hseq Hfree y hdr phase. simpl. intros Hy.
    have Hne : x ≠ y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at lookup_insert_ne //. exact (Hseq _ _ _ Hy).
  Qed.

  Lemma update_preserves_dictionaries w x header payload :
    dict_consistent (mapping w) -> dictionaries (mapping w) !! x = None ->
    dict_consistent (mapping (put_set w x header payload)).
  Proof.
    intros Hdict Hfree y hdr cells. simpl. intros Hy.
    have Hne : x ≠ y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at lookup_insert_ne //. exact (Hdict _ _ _ Hy).
  Qed.

  Lemma dictionary_preserves_sets w x header xs :
    set_consistent w -> sets w !! x = None ->
    set_consistent (SetWorld (put_dictionary (mapping w) x header xs) (sets w)).
  Proof.
    intros Hsets Hfree y hdr p Hy. simpl in Hy.
    have Hne : x ≠ y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at /= !lookup_insert_ne //. exact (Hsets _ _ _ Hy).
  Qed.

  Lemma sequence_preserves_sets w x header phase :
    set_consistent w -> sets w !! x = None ->
    set_consistent (SetWorld (DictionaryWorld (put_payload (seq w) x header phase)
      (dictionaries (mapping w))) (sets w)).
  Proof.
    intros Hsets Hfree y hdr p Hy. simpl in Hy.
    have Hne : x ≠ y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at /= !lookup_insert_ne //. exact (Hsets _ _ _ Hy).
  Qed.

  Lemma set_keys_live w x header payload :
    heap_closed (heap w) -> object_at (heap w) x (set_record header payload) ->
    items_live (seq w) (values payload).
  Proof. rewrite set_record_edges. intros Hheap Hx. eapply published_items_live; eassumption. Qed.

  Lemma update_set_closed w x header before payload :
    heap_closed (heap w) -> object_at (heap w) x (set_record header before) ->
    items_live (seq w) (values payload) ->
    heap_closed (sequence_heap (sequence_part (mapping (put_set w x header payload)))).
  Proof.
    intros Hclosed Hx Hlive. rewrite set_record_edges in Hx.
    rewrite /put_set /= set_record_edges.
    exact (change_payload_closed _ _ _ _ (Published ListPayload (values payload))
      Hclosed Hx (proj2 (full_slots_live _ _) Hlive)).
  Qed.
End Storage.

Section Transfers.
  Context {Id : Type}.
  Implicit Types (before after : set_payload Id) (incoming outgoing : list Id).

  (* Every strong edge that disappears must be returned, reassigned
     or accounted for by another edge. The permutation counts aliases. *)
  Definition balanced before incoming after outgoing :=
    incoming ++ values before ≡ₚ outgoing ++ values after.

  Lemma transfer_preserves before incoming after outgoing (P : Id -> Prop) :
    balanced before incoming after outgoing ->
    (forall y, y ∈ incoming -> P y) -> (forall y, y ∈ values before -> P y) ->
    (forall y, y ∈ outgoing -> P y) /\ (forall y, y ∈ values after -> P y).
  Proof.
    intros Hbalance Hin Hbefore.
    have Hlive : forall y, y ∈ outgoing ++ values after -> P y.
    { intros y Hy. rewrite /balanced in Hbalance. rewrite -Hbalance elem_of_app in Hy.
      destruct Hy; auto. }
    split; intros y Hy; apply Hlive; rewrite elem_of_app; auto.
  Qed.

  Lemma balanced_clear before :
    balanced before [] (SetPayload (empty_table 0) (pop_start before)) (values before).
  Proof. rewrite /balanced /= app_nil_r. reflexivity. Qed.
End Transfers.
