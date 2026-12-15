From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects.

(* A view of selected objects, e.g. built-in functions or descriptors.
   A runtime with several payload kinds can use a sum as the row type.
   Others can be present in the heap with no entry in this view. *)
Record table_world (Id Data : Type) `{Countable Id} := TableWorld {
  table_heap : object_heap Id;
  rows : gmap Id Data
}.
Arguments table_world _ _ {_ _}.
Arguments TableWorld {Id Data _ _} _ _.
Arguments table_heap {Id Data _ _} _.
Arguments rows {Id Data _ _} _.

Section Table.
  Context `{Countable Id} {Data : Type}.
  Variable describe : Data -> object_record Id.
  Implicit Types (w : table_world Id Data) (x : Id) (d : Data).

  Definition agrees w := forall x d, rows w !! x = Some d ->
    object_at (table_heap w) x (describe d).

  Definition install_row w x d :=
    TableWorld (<[x := Some (describe d)]> (table_heap w)) (<[x := d]> (rows w)).
  Definition retire_row w x :=
    TableWorld (<[x := None]> (table_heap w)) (delete x (rows w)).

  Lemma fresh_row w x :
    agrees w -> table_heap w !! x = None -> rows w !! x = None.
  Proof.
    intros Hag Hx. destruct (rows w !! x) as [d|] eqn:Hd; last done.
    specialize (Hag _ _ Hd). by rewrite /object_at Hx in Hag.
  Qed.

  Lemma install_agrees w x d : agrees w -> agrees (install_row w x d).
  Proof.
    intros Hag y row. simpl. destruct (decide (x = y)) as [->|Hne].
    - rewrite lookup_insert_eq. intros [= <-]. by rewrite /object_at lookup_insert_eq.
    - rewrite lookup_insert_ne // /object_at lookup_insert_ne //. apply Hag.
  Qed.

  Lemma retire_agrees w x : agrees w -> agrees (retire_row w x).
  Proof.
    intros Hag y d. simpl. destruct (decide (x = y)) as [->|Hne].
    - by rewrite lookup_delete_eq.
    - rewrite lookup_delete_ne // /object_at lookup_insert_ne //. apply Hag.
  Qed.

  Lemma new_row_valid w x d :
    table_heap w !! x = None -> record_valid (table_heap w) (describe d) ->
    record_valid (table_heap (install_row w x d)) (describe d).
  Proof.
    intros Hfresh Hvalid. eapply record_valid_mono; [apply live_insert| |exact Hvalid].
    intros y (rec & bases & Hy & Hbases). exists rec, bases. split; last done.
    unfold object_at in *. simpl. rewrite lookup_insert_ne //.
    intros ->. congruence.
  Qed.
End Table.

Lemma ordinary_valid `{Countable Id} (h : object_heap Id) cls refs :
  is_class h cls -> Forall (live h) refs ->
  record_valid h (ObjectRecord cls Ordinary ∅ refs).
Proof.
  intros Hclass Hlive. split.
  - intros y [[Heq|[]]|[[key Hlookup]|[Hy|[]]]].
    + simpl in Heq. subst. by apply live_class.
    + by rewrite /= lookup_empty in Hlookup.
    + by eapply Forall_forall.
  - intros y [Heq|[]]. by simpl in Heq; subst.
Qed.

(* Replacing a payload preserves every live object and every class.
   Requiring the same kind also preserves tuple contents and class bases. *)
Lemma replace_closed `{Countable Id} (h : object_heap Id) x old new :
  heap_closed h -> object_at h x old -> kind old = kind new ->
  record_valid h new -> heap_closed (<[x := Some new]> h).
Proof.
  intros Hclosed Hx Hkind Hvalid.
  have Hclasses : forall z, is_class h z -> is_class (<[x := Some new]> h) z.
  { intros z (rec & bases & Hrec & Hbase).
    destruct (decide (x = z)) as [->|Hne].
    - unfold object_at in *. assert (rec = old) by congruence. subst rec.
      exists new, bases. split; [by rewrite /object_at lookup_insert_eq|congruence].
    - exists rec, bases. split; last done. by rewrite /object_at lookup_insert_ne. }
  intros z rec Hz. eapply record_valid_mono; [apply live_insert|exact Hclasses|].
  rewrite /object_at in Hz. destruct (decide (x = z)) as [->|Hne].
  - rewrite lookup_insert_eq in Hz. by injection Hz as <-.
  - rewrite lookup_insert_ne // in Hz. by eapply Hclosed.
Qed.
