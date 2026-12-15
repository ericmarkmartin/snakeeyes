From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Objects Indexed Construction SequenceStorage.

(* None in the name position denotes the unique unnamed-field marker.
   The C terminator is outside this list. Names are UTF-8 octets. *)
Record member := Member {
  member_name : option (list Z);
  member_doc : option (list Z)
}.

Record description := Description {
  qualified : list Z;
  documentation : option (list Z);
  fields : list member;
  visible : nat
}.

Definition arity d := length (fields d).
Definition invisible d := arity d - visible d.
Definition match_args d := omap member_name (take (visible d) (fields d)).
Definition anonymous d := arity d - length (omap member_name (fields d)).

Definition valid_description d :=
  visible d <= arity d /\
  Forall (fun field => is_Some (member_name field)) (drop (visible d) (fields d)).

Lemma unnamed_is_visible d i field :
  valid_description d -> fields d !! i = Some field -> member_name field = None ->
  i < visible d.
Proof.
  intros [_ Hnames] Hi Hnone. destruct (decide (i < visible d)); first done.
  have Hlookup : drop (visible d) (fields d) !! (i - visible d) = Some field.
  { rewrite lookup_drop. replace (visible d + (i - visible d)) with i by lia. done. }
  apply list_elem_of_lookup_2 in Hlookup.
  rewrite Forall_forall in Hnames. destruct (Hnames _ Hlookup). congruence.
Qed.

Section Payload.
  Context {Id : Type}.
  Implicit Types (cls x y : Id) (slots : list (option Id)) (items : list Id).

  Definition vacant_fields d : list (option Id) := vacant (Z.of_nat (arity d)).

  (* An incomplete object is private. Its initialized fields already
     keep their referents alive. Once complete, only the visible prefix
     is in the normal tuple view. *)
  Definition row cls d slots :=
    match initialized slots with
    | Some items => ObjectRecord cls (TupleItems (take (visible d) items)) ∅
                                (drop (visible d) items)
    | None => ObjectRecord cls Ordinary ∅ (occupied slots)
    end.

  Lemma row_ready cls d items :
    row cls d (Some <$> items) =
    sequence_record (SequenceHeader cls ∅ (drop (visible d) items))
      (Published TuplePayload (take (visible d) items)).
  Proof. by rewrite /row initialized_full /sequence_record /= initialized_full. Qed.

  Lemma visible_size cls d items :
    valid_description d -> length items = arity d ->
    exists prefix, kind (row cls d (Some <$> items)) = TupleItems prefix /\
      length prefix = visible d.
  Proof.
    intros [Hn _] Hlen. rewrite /row initialized_full /=.
    exists (take (visible d) items). split; [done|rewrite length_take; lia].
  Qed.

  Lemma row_edges cls d slots y :
    strong_edge (row cls d slots) y <-> cls = y \/ Some y ∈ slots.
  Proof.
    rewrite /row /strong_edge /class_edge. destruct (initialized slots) as [items|] eqn:H; simpl.
    - apply initialized_exact in H. rewrite H full_slot_member.
      setoid_rewrite lookup_empty. have Hsplit : y ∈ items <->
        y ∈ take (visible d) items \/ y ∈ drop (visible d) items.
      { by rewrite -elem_of_app take_drop. }
      naive_solver.
    - setoid_rewrite lookup_empty. rewrite occupied_member. naive_solver.
  Qed.

  Lemma field_filled slots n x :
    at_index slots n = Some None ->
    let later := replace_at slots n (Some x) in
    length later = length slots /\ at_index later n = Some (Some x) /\
      at_index later n <> Some None.
  Proof.
    intros H later. have Hnew : at_index later n = Some (Some x) by eapply replacement_visible; eassumption.
    split; first by eapply replace_at_length; eassumption. split; [done|congruence].
  Qed.

  Lemma hidden_field cls d items i y :
    visible d <= i -> items !! i = Some y ->
    take (visible d) items !! i = None /\
    strong_edge (row cls d (Some <$> items)) y.
  Proof.
    intros Hhidden Hy. split.
    - apply lookup_ge_None_2. rewrite length_take. lia.
    - rewrite row_edges full_slot_member. right. by eapply list_elem_of_lookup_2; eassumption.
  Qed.
End Payload.

Record row_model (W O E : Type) := {
  names_valid : description -> Prop;
  make_class : description -> effect W O E;
  registered : W -> O -> description -> Prop;
  allocate_row : O -> description -> effect W O E;
  store_field : O -> Z -> O -> W -> W -> Prop;
  public_items : W -> O -> option (list O)
}.
Arguments names_valid {W O E} _.
Arguments make_class {W O E} _.
Arguments registered {W O E} _.
Arguments allocate_row {W O E} _.
Arguments store_field {W O E} _.
Arguments public_items {W O E} _.

Section Semantics.
  Context {W O E : Type}.
  Variable m : row_model W O E.

  Definition create_type d : effect W O E :=
    fun w out after => make_class m d w out after /\
      match out with Returned cls => registered m after cls d | Raised _ => True end.

  Definition write_field x (slots : list (option O)) n item w updated after :=
    at_index slots n = Some None /\ updated = replace_at slots n (Some item) /\
    store_field m x n item w after.

  Lemma write_once x slots n item w updated after :
    write_field x slots n item w updated after ->
    at_index updated n = Some (Some item) /\
    forall y later final, ~write_field x updated n y after later final.
  Proof.
    intros [Hhole [-> _]]. pose proof (field_filled _ _ item Hhole) as [_ [Hnew Hfull]].
    split; first done. intros y later final [Hbad _]. contradiction.
  Qed.
End Semantics.

Section Heap.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x cls item : Id) (slots : list (option Id)).

  Lemma row_is_instance cls d slots :
    class_id (row cls d slots) = cls /\
    (forall bases, kind (row cls d slots) <> ClassBases bases) /\
    (forall y, class_edge (row cls d slots) y <-> cls = y).
  Proof.
    rewrite /row /class_edge. destruct (initialized slots); simpl; naive_solver.
  Qed.

  Lemma field_live h x cls d slots n item :
    heap_closed h -> object_at h x (row cls d slots) ->
    at_index slots n = Some (Some item) -> live h item.
  Proof.
    intros Hclosed Hx Hn. apply (proj1 (Hclosed _ _ Hx)), row_edges. right.
    unfold at_index in Hn. destruct (Z.ltb n 0); first discriminate.
    apply list_elem_of_In. eapply nth_error_In; eassumption.
  Qed.

  Lemma fill_closed h x cls d slots n item :
    heap_closed h -> object_at h x (row cls d slots) -> live h item ->
    heap_closed (<[x := Some (row cls d (replace_at slots n (Some item)))]> h).
  Proof.
    intros Hclosed Hx Hitem.
    set (next := row cls d (replace_at slots n (Some item))).
    have Hclasses : forall c, is_class h c -> is_class (<[x := Some next]> h) c.
    { intros c (r & bases & Hr & Hk).
      destruct (decide (x = c)) as [->|Hne].
      - unfold object_at in *. have Heq : r = row cls d slots by congruence. subst r.
        exfalso. by eapply (proj1 (proj2 (row_is_instance cls d slots)) bases).
      - exists r, bases. split; last done. by rewrite /object_at lookup_insert_ne. }
    intros y r Hy. eapply record_valid_mono; [apply live_insert|exact Hclasses|].
    destruct (decide (x = y)) as [->|Hne]; last first.
    { rewrite /object_at lookup_insert_ne // in Hy. exact (Hclosed _ _ Hy). }
    rewrite /object_at lookup_insert_eq in Hy. inversion Hy; subst r.
    destruct (Hclosed _ _ Hx) as [Hedges Hclass]. split; intros z Hz.
    - apply row_edges in Hz as [Hcls|Hslot].
      + apply Hedges. by apply row_edges; left.
      + apply replace_at_member in Hslot as [[= ->]|Hold]; first done.
        apply Hedges. by apply row_edges; right.
    - apply Hclass. apply (proj2 (proj2 (row_is_instance _ _ _))).
      by apply (proj2 (proj2 (row_is_instance _ _ _))) in Hz.
  Qed.
End Heap.
