From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Text Collection Tracing.

(* The operand in the instruction is an index. The table records both the
   Python object supplied to lookup and the spelling known to the compiler.
   Equal spellings need not imply equal identities. *)
Definition code_names (Id : Type) := list (Id * text).
Definition name_ids {Id} (table : code_names Id) : list Id := fst <$> table.
Definition name_at {Id} (table : code_names Id) (i : nat) := table !! i.

Lemma name_index {Id} (table : code_names Id) n x key :
  name_at table n = Some (x, key) -> name_ids table !! n = Some x.
Proof. rewrite /name_at /name_ids list_lookup_fmap. intros Hi. simpl in *. by rewrite Hi. Qed.

Section Payload.
  Context {W Id E : Type}.
  Variable tm : text_model W Id E.

  Definition names_valid w (table : code_names Id) :=
    Forall (λ entry, string_view tm w entry.1 entry.2) table.

  Lemma name_payload w table n x key :
    names_valid w table -> name_at table n = Some (x, key) ->
    valid_text key /\ payload tm w x = Some key.
  Proof.
    intros Hvalid Hi. apply list_elem_of_lookup_2 in Hi.
    apply (proj1 (Forall_forall _ _) Hvalid) in Hi. by destruct Hi.
  Qed.

  (* A callback can change the dictionary where a name resolves. Only the
     immutable payloads of the rooted strings have to survive. *)
  Lemma names_valid_after w w' table :
    names_valid w table ->
    (forall x, x ∈ name_ids table -> payload tm w' x = payload tm w x) ->
    names_valid w' table.
  Proof.
    intros Hvalid Hstable. apply Forall_forall. intros [x k] Hx.
    destruct (list_elem_of_lookup_1 _ _ Hx) as [i Hi].
    specialize (Hstable x (list_elem_of_lookup_2 _ _ _ (name_index table i x k Hi))).
    apply (proj1 (Forall_forall _ _) Hvalid) in Hx. rewrite /string_view /= Hstable. exact Hx.
  Qed.

  Lemma name_agreement w table i j x a b :
    names_valid w table -> name_at table i = Some (x, a) ->
    name_at table j = Some (x, b) -> a = b.
  Proof.
    intros Hvalid Hi Hj. destruct (name_payload _ _ _ _ _ Hvalid Hi),
      (name_payload _ _ _ _ _ Hvalid Hj). congruence.
  Qed.
End Payload.

(* An implementation can represent either a names table or a constant
   table by a tuple reached from a code object. The edge index is a
   logical projection, independent of the physical layout of the code. *)
Section Graph.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (code tuple : Id) (edge : nat)
    (entries : list Id).

  Definition code_table h code edge tuple entries :=
    exists dc dt, object_at h code dc /\ extra_edges dc !! edge = Some tuple /\
      object_at h tuple dt /\ kind dt = TupleItems entries.

  Lemma code_table_unique h code edge tuple tuple' entries entries' :
    code_table h code edge tuple entries ->
    code_table h code edge tuple' entries' ->
    tuple = tuple' /\ entries = entries'.
  Proof.
    intros (d & t & Hc & He & Ht & Hk) (d' & t' & Hc' & He' & Ht' & Hk').
    unfold object_at in *. assert (d = d') by congruence. subst d'.
    assert (tuple = tuple') by congruence. subst tuple'.
    assert (t = t') by congruence. subst t'. split; congruence.
  Qed.

  Lemma code_table_live h code edge tuple entries :
    heap_closed h -> code_table h code edge tuple entries ->
    Forall (live h) entries.
  Proof.
    intros Hh (_ & dt & _ & _ & Ht & Hk). apply Forall_forall. intros x Hx.
    apply list_elem_of_lookup_1 in Hx as [i Hi]. eapply tuple_item_live; eassumption.
  Qed.

  Lemma code_table_sweep h roots code edge tuple entries :
    heap_closed h -> rooted h roots -> reaches h roots code ->
    code_table h code edge tuple entries ->
    code_table (sweep h roots) code edge tuple entries.
  Proof.
    intros Hh Hr Hcode (dc & dt & Hc & He & Ht & Hk).
    exists dc, dt. repeat split; try assumption.
    - apply sweep_record. split; first done. by apply (mark_exact _ _ Hh Hr).
    - apply sweep_record. split; first done. apply (mark_exact _ _ Hh Hr).
      eapply ReachEdge; [exact Hcode|exact Hc|]. right; right; left.
      eapply list_elem_of_lookup_2; exact He.
  Qed.
End Graph.
