From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Indexed Construction Result Collections
  SequenceStorage SequenceProducts SequenceDispatch.

(* PySequence_List creates an empty list before extending it. If the
   copy fails the partially constructed list is still empty when its
   root is dropped. Keep that release visible in the model. *)
Section Collect.
  Context `{Countable Id, E : Type}.
  Variable effects : sequence_effects Id E.
  Local Notation state := (sequence_world Id).
  Implicit Types (x y : Id) (w after : state) (ys : list Id) (k : array_kind)
    (out : api_result Id E).

  Definition new_list_at w x :=
    sequence_heap w !! x = None /\ is_class (sequence_heap w) (family_class effects ListPayload).

  Definition list_materialized w ys out after :=
    match out with
    | Returned x => new_list_at w x /\ after = copied effects w ListPayload x ys
    | Raised err =>
        on_build_error effects AllocationFailed w err after \/
        exists x, new_list_at w x /\ ys ≠ [] /\
          let mid := copied effects w ListPayload x [] in
          on_build_error effects AllocationFailed mid err mid /\
          on_item_release effects x mid after
    end.

  Definition exact_collection k w y :=
    match exact_family effects w y, k with
    | Some ListPayload, ListPayload | Some TuplePayload, TuplePayload => true
    | _, _ => false
    end.

  Variable base : collection_model state Id E.

  Definition collect_materialize path y w snapshot out after :=
    match path, exact_family effects w y with
    | IterateList, Some k =>
        snapshot = w /\ exists ys, storage_contents k w y = Some ys /\
          list_materialized w ys out after
    | _, _ => materialize base path y w snapshot out after
    end.

  Definition list_collection : collection_model state Id E :=
    {| Collections.arrays := storage_arrays effects;
       entries := entries base;
       exact_dict := exact_dict base;
       exact_array := exact_collection;
       materialize := collect_materialize;
       new_dict := new_dict base;
       detach := detach base;
       drop_entries := drop_entries base;
       build_set := build_set base;
       set_elements := set_elements base |}.

  Lemma list_conversion w y header k ys out after :
    payloads w !! y = Some (header, Published k ys) ->
    sequence_class header = family_class effects k ->
    collect_call list_collection SequenceList y w out after <->
      list_materialized w ys out after.
  Proof.
    intros Hy Hclass.
    have Hkind : exact_family effects w y = Some k.
    { by rewrite /exact_family Hy bool_decide_true. }
    have Hread : storage_contents k w y = Some ys.
    { rewrite /storage_contents Hy. destruct k; by rewrite /= initialized_full. }
    split.
    - intros [snapshot [Hcopy _]]. change (collect_materialize IterateList y w snapshot out after) in Hcopy.
      rewrite /collect_materialize Hkind Hread in Hcopy.
      by destruct Hcopy as [_ [zs [[= <-] Hresult]]].
    - intros Hstep. exists w. split.
      + change (collect_materialize IterateList y w w out after).
        rewrite /collect_materialize Hkind. by split; [done|exists ys].
      + destruct out as [x|err]; last done. destruct Hstep as [_ ->].
        change (exact_collection ListPayload (copied effects w ListPayload x ys) x = true).
        by rewrite /exact_collection /exact_family /copied /put_payload /= lookup_insert_eq
          /fresh_header /= bool_decide_true.
  Qed.
End Collect.
