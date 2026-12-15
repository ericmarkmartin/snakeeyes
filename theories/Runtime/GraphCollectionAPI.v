From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  Indexed Collections SequenceIterator SequenceStorage SequenceProducts
  HintExample ArrayDrainExample ArraySchedule GraphCollection.
Import ListNotations.

Section Profile.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Local Notation ops := (operations cfg).
  Local Notation src := (source_id cfg).
  Local Notation state := (queue_state Id).
  Implicit Types (w after : state) (x y : Id) (k : array_kind).

  Definition same_queue w after :=
    waiting after = waiting w /\ retained after = retained w /\ spare after = spare w.

  Definition storage : array_model state Id Id := {|
    contents k w x := storage_contents k (graph w) x;
    index_failure why w e after :=
      same_queue w after /\ on_index_error ops why (graph w) e (graph after);
    release_item x w after :=
      same_queue w after /\ on_item_release ops x (graph w) (graph after);
    commit_list x items w after :=
      same_queue w after /\ commit_items x items (graph w) (graph after)
  |}.

  Definition exact k w x :=
    match payloads (graph w) !! x with
    | Some (h, Published family _) =>
        match k,family with
        | ListPayload,ListPayload | TuplePayload,TuplePayload =>
            bool_decide (sequence_class h = family_class ops k)
        | _,_ => false
        end
    | _ => false
    end.

  Lemma source_unknown w k : safe cfg w -> exact k w src = false.
  Proof. intros Hsafe. by rewrite /exact (source_opaque _ _ Hsafe). Qed.

  Lemma exact_output w k y later : exact k (committed cfg w k y later) y = true.
  Proof.
    rewrite /exact /committed /copied /= lookup_insert_eq /=.
    by destruct k; rewrite /= bool_decide_true.
  Qed.

  Lemma contents_output w k y later :
    contents storage k (committed cfg w k y later) y = Some (waiting w).
  Proof. by eapply (public_contents ops); rewrite /= lookup_insert_eq. Qed.

  Variable base : collection_model state Id Id.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Local Notation action := (convert cfg f n).

  Definition iterate k path x w seen out after :=
    if bool_decide (x = src)
    then seen = w /\ related (action k) w out after
    else materialize base path x w seen out after.

  Definition model : collection_model state Id Id := {|
    arrays := storage;
    entries := entries base;
    exact_dict := exact_dict base;
    exact_array := exact;
    materialize path :=
      match path with
      | IterateList => iterate ListPayload path
      | IterateTuple => iterate TuplePayload path
      | _ => materialize base path
      end;
    new_dict := new_dict base;
    detach := detach base;
    drop_entries := drop_entries base;
    build_set := build_set base;
    set_elements := set_elements base
  |}.

  Lemma shape w k :
    match (action k w).1 with
    | Returned y => exact k (action k w).2 y = true
    | Raised _ => True
    end.
  Proof.
    rewrite /convert. destruct (spare w); first done.
    destruct (forecast _ _ _ _); first done. apply exact_output.
  Qed.

  Lemma selected w k out after :
    safe cfg w ->
    collect_call model (sequence_op k) src w out after <->
    related (action k) w out after.
  Proof.
    intros Hsafe. have Hroute :
      select_route model (sequence_op k) w src =
        Some (match k with ListPayload => IterateList | TuplePayload => IterateTuple end).
    { destruct k; first done.
      change ((if exact TuplePayload w src then None else
        if exact ListPayload w src then Some CopyList else Some IterateTuple) = Some IterateTuple).
      by rewrite !source_unknown. }
    rewrite /collect_call Hroute.
    have Hshape := shape w k.
    destruct k; cbn [materialize model result_shape exact_array];
      rewrite /iterate bool_decide_true //.
    all: split; first by intros (seen & [_ Hactual] & _).
    all: intros [-> ->]; exists w; split; [done|exact Hshape].
  Qed.

  Lemma conversion k w :
    safe cfg w -> effect_at (collect_call model (sequence_op k) src)
      w (action k w).1 (action k w).2.
  Proof. intros Hw out after. exact (selected w k out after Hw). Qed.
End Profile.
