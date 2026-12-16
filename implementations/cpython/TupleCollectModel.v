From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Indexed Construction Result Collections
  SequenceStorage SequenceProducts SequenceDispatch.

From SnakeEyes.CPython Require Import ListCollectModel.

Section TupleCollection.
  Context `{Countable Id, E : Type}.
  Variable effects : sequence_effects Id E.
  Variable empty : Id.
  Local Notation state := (sequence_world Id).
  Implicit Types (x y : Id) (w after : state) (ys : list Id)
    (out : api_result Id E).

  Definition exact_empty w :=
    storage_contents TuplePayload w empty = Some [] ∧
      exact_family effects w empty = Some TuplePayload.

  Definition new_tuple_at w x :=
    sequence_heap w !! x = None ∧ is_class (sequence_heap w) (family_class effects TuplePayload).

  (* A nonempty list is copied into fresh storage. The empty conversion
     returns a reference to an existing singleton and cannot fail. *)
  Definition tuple_materialized w ys out after :=
    match ys with
    | [] => out = Returned empty ∧ after = w ∧ exact_empty w
    | _ :: _ =>
        match out with
        | Returned x => new_tuple_at w x ∧ after = copied effects w TuplePayload x ys
        | Raised err => on_build_error effects AllocationFailed w err after
        end
    end.

  Variable base : collection_model state Id E.
  Local Notation inherited := (list_collection effects base).

  Definition convert_materialize path y w snapshot out after :=
    match path with
    | CopyList => snapshot = w ∧ ∃ ys, storage_contents ListPayload w y = Some ys ∧
                    tuple_materialized w ys out after
    | _ => materialize inherited path y w snapshot out after
    end.

  Definition tuple_collection : collection_model state Id E :=
    {| Collections.arrays := storage_arrays effects;
       entries := entries base;
       exact_dict := exact_dict base;
       exact_array := exact_collection effects;
       materialize := convert_materialize;
       new_dict := new_dict base;
       detach := detach base;
       drop_entries := drop_entries base;
       build_set := build_set base;
       set_elements := set_elements base |}.

  Lemma tuple_values w x ys :
    storage_contents TuplePayload (copied effects w TuplePayload x ys) x = Some ys.
  Proof. by rewrite /storage_contents /copied /put_payload /= lookup_insert_eq /= initialized_full. Qed.

  Lemma tuple_copy_route op y w ys out after :
    select_route tuple_collection op w y = Some CopyList ->
    storage_contents ListPayload w y = Some ys ->
    collect_call tuple_collection op y w out after <-> tuple_materialized w ys out after.
  Proof.
    intros Hroute Hys. rewrite /collect_call Hroute. split.
    - intros [snapshot [[_ [zs [Hz Hcopy]]] _]]. by rewrite Hys in Hz; injection Hz as <-.
    - intros Hcopy. exists w. split.
      + split; first done. by exists ys.
      + destruct out as [x|err]; last done. exists ys. split; first done.
        destruct ys as [|z ys].
        * destruct Hcopy as [[= ->] [-> [Hempty _]]]. done.
        * destruct Hcopy as [_ ->]. apply tuple_values.
  Qed.

  Lemma list_to_tuple_call y w ys out after :
    storage_contents ListPayload w y = Some ys ->
    collect_call tuple_collection ListTuple y w out after <-> tuple_materialized w ys out after.
  Proof. apply tuple_copy_route. done. Qed.

  Lemma exact_list_to_tuple_call y w ys header out after :
    payloads w !! y = Some (header, Published ListPayload ys) ->
    sequence_class header = family_class effects ListPayload ->
    collect_call tuple_collection SequenceTuple y w out after <-> tuple_materialized w ys out after.
  Proof.
    intros Hy Hclass. apply tuple_copy_route.
    - by rewrite /select_route /= /exact_collection /exact_family Hy bool_decide_true.
    - by rewrite /storage_contents Hy /= initialized_full.
  Qed.

  Lemma exact_tuple_call y w ys header out after :
    payloads w !! y = Some (header, Published TuplePayload ys) ->
    sequence_class header = family_class effects TuplePayload ->
    collect_call tuple_collection SequenceTuple y w out after <-> out = Returned y ∧ after = w.
  Proof.
    intros Hy Hclass.
    by rewrite /collect_call /select_route /= /exact_collection /exact_family Hy bool_decide_true.
  Qed.
End TupleCollection.
