From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.

(* IDs identify logical objects for the lifetime of one interpreter. An
   implementation can move objects or recycle addresses independently.
   Attribute names are sequences of code points. This is a view of strong
   edges, not an implementation of lookup, descriptors or the MRO. *)
Inductive object_kind (Id : Type) :=
| Ordinary
| TupleItems (items : list Id)
| ClassBases (bases : list Id).
Arguments Ordinary {Id}.
Arguments TupleItems {Id} _.
Arguments ClassBases {Id} _.

Record object_record (Id : Type) := ObjectRecord {
  class_id : Id;
  kind : object_kind Id;
  attributes : gmap (list Z) Id;
  (* Other strong edges, e.g. a closure's captured values. *)
  extra_edges : list Id
}.
Arguments ObjectRecord {Id} _ _ _ _.
Arguments class_id {Id} _.
Arguments kind {Id} _.
Arguments attributes {Id} _.
Arguments extra_edges {Id} _.

Definition class_edge {Id} (d : object_record Id) y :=
  class_id d = y \/
  match kind d with ClassBases bases => y ∈ bases | _ => False end.

Definition strong_edge {Id} (d : object_record Id) y :=
  class_edge d y \/ (exists key, attributes d !! key = Some y) \/
  y ∈ extra_edges d \/ match kind d with TupleItems items => y ∈ items | _ => False end.

Definition put_attribute {Id} (d : object_record Id) key value :=
  ObjectRecord (class_id d) (kind d) (<[key := value]> (attributes d)) (extra_edges d).

Section Objects.
  Context `{Countable Id}.

  (* Missing = never allocated. Present None = retired. *)
  Definition object_heap := gmap Id (option (object_record Id)).
  Implicit Types (h : object_heap) (x y : Id) (d : object_record Id).

  Definition object_at h x d := h !! x = Some (Some d).
  Definition live h x := exists d, object_at h x d.
  Definition is_class h x := exists d bases, object_at h x d /\ kind d = ClassBases bases.

  Definition record_valid h d :=
    (forall y, strong_edge d y -> live h y) /\
    (forall y, class_edge d y -> is_class h y).

  Definition heap_closed h := forall x d, object_at h x d -> record_valid h d.

  Definition no_incoming h x :=
    forall y d, y <> x -> object_at h y d -> ~ strong_edge d x.

  Lemma live_class h x : is_class h x -> live h x.
  Proof. intros (d & bases & Hx & _); by exists d. Qed.

  Lemma class_of_live h x d :
    heap_closed h -> object_at h x d -> is_class h (class_id d).
  Proof. intros Hh Hx. apply (proj2 (Hh _ _ Hx)). by left. Qed.

  Lemma tuple_item_live h x d items (i : nat) y :
    heap_closed h -> object_at h x d -> kind d = TupleItems items ->
    items !! i = Some y -> live h y.
  Proof.
    intros Hh Hx Hkind Hi. apply (proj1 (Hh _ _ Hx)).
    right; right; right. rewrite Hkind. eapply list_elem_of_lookup_2; eassumption.
  Qed.

  Lemma attribute_live h x d key y :
    heap_closed h -> object_at h x d -> attributes d !! key = Some y -> live h y.
  Proof. intros Hh Hx Hkey. apply (proj1 (Hh _ _ Hx)). right; left. by exists key. Qed.

  Lemma empty_closed : heap_closed ∅.
  Proof. intros x d. rewrite /object_at lookup_empty. discriminate. Qed.

  Lemma live_insert h x d y :
    live h y -> live (<[x := Some d]> h) y.
  Proof.
    intros [v Hv]. destruct (decide (x = y)) as [->|Hne].
    - exists d. by apply lookup_insert_eq.
    - exists v. by rewrite /object_at lookup_insert_ne.
  Qed.

  Lemma record_valid_mono h h' d :
    (forall y, live h y -> live h' y) ->
    (forall y, is_class h y -> is_class h' y) ->
    record_valid h d -> record_valid h' d.
  Proof.
    intros Hlive Hclass [He Hc]. split; intros y Hy.
    - by apply Hlive, He.
    - by apply Hclass, Hc.
  Qed.

  Lemma heap_allocate h x d :
    heap_closed h -> h !! x = None ->
    record_valid (<[x := Some d]> h) d ->
    heap_closed (<[x := Some d]> h).
  Proof.
    intros Hh Hfresh Hd y v. unfold object_at. destruct (decide (x = y)) as [->|Hne].
    - rewrite lookup_insert_eq. intros [= <-]. exact Hd.
    - rewrite lookup_insert_ne //. intros Hy.
      eapply record_valid_mono; [apply live_insert| |exact (Hh _ _ Hy)].
      intros z (c & bases & Hc & Hbases). exists c, bases. split; last done.
      unfold object_at in *. rewrite lookup_insert_ne; last done. intros ->. congruence.
  Qed.

  Lemma put_attribute_valid h d key y :
    live h y -> record_valid h d -> record_valid h (put_attribute d key y).
  Proof.
    intros Hy [Hedges Htypes]. split; last exact Htypes.
    intros z [Ht|[(k & Hk)|He]].
    - apply Hedges. by left.
    - simpl in Hk. destruct (decide (key = k)) as [->|Hne].
      + rewrite lookup_insert_eq in Hk. congruence.
      + rewrite lookup_insert_ne // in Hk. apply Hedges. right; left. by exists k.
    - apply Hedges. by right; right.
  Qed.

  Lemma heap_put_attribute h x d key y :
    heap_closed h -> object_at h x d -> live h y ->
    heap_closed (<[x := Some (put_attribute d key y)]> h).
  Proof.
    intros Hh Hx Hy. set (d' := put_attribute d key y).
    assert (Hclasses : forall z, is_class h z -> is_class (<[x := Some d']> h) z).
    { intros z (c & bases & Hc & Hbases). destruct (decide (x = z)) as [->|Hne].
      - unfold object_at in *. assert (d = c) by congruence. subst c.
        exists d', bases. split; [apply lookup_insert_eq|exact Hbases].
      - exists c, bases. split; last done. by rewrite /object_at lookup_insert_ne. }
    intros z v Hv. eapply record_valid_mono; [apply live_insert | exact Hclasses |].
    unfold object_at in Hv. destruct (decide (x = z)) as [->|Hne].
    - rewrite lookup_insert_eq in Hv. inversion Hv; subst v. apply put_attribute_valid; auto.
      exact (Hh _ _ Hx).
    - rewrite lookup_insert_ne // in Hv. exact (Hh _ _ Hv).
  Qed.

  (* Individual retirement is one sufficient rule. Cycles may require
     retiring a set of objects simultaneously. *)
  Lemma heap_retire h x :
    heap_closed h -> no_incoming h x -> heap_closed (<[x := None]> h).
  Proof.
    intros Hh Hnone y d. unfold object_at. destruct (decide (x = y)) as [->|Hne].
    - rewrite lookup_insert_eq. discriminate.
    - rewrite lookup_insert_ne //. intros Hy. destruct (Hh _ _ Hy) as [Hedge Hclass].
      assert (Hneq : forall z, strong_edge d z -> x <> z).
      { intros z Hz ->. apply (Hnone y d); [congruence|exact Hy|exact Hz]. }
      split.
      + intros z Hz. destruct (Hedge z Hz) as [v Hv]. exists v.
        by rewrite /object_at lookup_insert_ne; [apply Hneq|].
      + intros z Hz. destruct (Hclass z Hz) as (c & bases & Hc & Hbases).
        exists c, bases. split; last done. rewrite /object_at lookup_insert_ne; last done.
        apply Hneq. by left.
  Qed.
End Objects.
Arguments object_heap _ {_ _}.
