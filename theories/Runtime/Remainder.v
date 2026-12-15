From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Indexed
  Collections SequenceIterator SequenceStorage SequenceProducts HintExample ArrayDrainExample
  ArraySchedule GraphCollection GraphCollectionAPI.
Import ListNotations.

(* Keep the first result while iterating over the original source a
   second time. A genuine Python iterable may restart or raise. *)
Definition remaining {W O E} (m : collection_model W O E)
    (release : O -> option E -> W -> W -> Prop) x :=
  chain (collect_call m SequenceTuple x)
    (λ tmp, cleanup release tmp (collect_call m SequenceList x)).

Section Queue.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable base : collection_model (queue_state Id) Id Id.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Local Notation state := (queue_state Id).
  Local Notation step := (convert cfg f n).
  Local Notation m := (GraphCollectionAPI.model cfg base f n).

  Definition once := bind (step TuplePayload) (λ _, step ListPayload).
  Definition inert (_ : Id) (_ : option Id) (w after : state) := after = w.

  Lemma computed w :
    safe cfg w ->
    effect_at (remaining m inert (source_id cfg)) w (once w).1 (once w).2.
  Proof.
    intros Hsafe. have Hfirst := conversion cfg base f n TuplePayload w Hsafe.
    have Hafter := safe_after cfg w f n TuplePayload Hsafe.
    rewrite /once /bind. destruct (step TuplePayload w) as [[y|e] mid].
    - eapply chain_success_at; first exact Hfirst.
      eapply cleanup_at; first exact (conversion cfg base f n ListPayload mid Hafter).
      by intros.
    - by eapply chain_error_at.
  Qed.

  Lemma first_error w e after :
    step TuplePayload w = (Raised e,after) -> once w = (Raised e,after).
  Proof. intros Hrun. by rewrite /once /bind Hrun. Qed.

  Lemma one_slot w y :
    spare w = [y] -> forecast f n TuplePayload (length (waiting w)) = None ->
    once w = (Raised (memory cfg),committed cfg w TuplePayload y []).
  Proof. intros Hslot Hallow. by rewrite /once /bind /convert Hslot Hallow. Qed.

  Lemma two_slots w y z later :
    spare w = y :: z :: later ->
    forecast f n TuplePayload (length (waiting w)) = None ->
    forecast f n ListPayload 0%nat = None ->
    let mid := committed cfg w TuplePayload y (z :: later) in
    once w = (Returned z,committed cfg mid ListPayload z later).
  Proof.
    intros Hspare Hfirst Hsecond.
    rewrite /once /bind /convert Hspare Hfirst.
    change (waiting (committed cfg w TuplePayload y (z :: later))) with ([] : list Id).
    by rewrite Hsecond.
  Qed.

  Lemma snapshots w y z later :
    safe cfg w -> spare w = y :: z :: later ->
    let mid := committed cfg w TuplePayload y (z :: later) in
    let last := committed cfg mid ListPayload z later in
    y ≠ z /\ contents (storage cfg) TuplePayload last y = Some (waiting w) /\
    contents (storage cfg) ListPayload last z = Some [].
  Proof.
    intros Hsafe Hspare mid last.
    have Hdistinct := distinct _ _ Hsafe.
    rewrite Hspare NoDup_cons in Hdistinct.
    have Hne : z ≠ y.
    { intros ->. apply (proj1 Hdistinct). by left. }
    split; first done. split.
    - change (storage_contents TuplePayload (graph last) y = Some (waiting w)).
      rewrite /storage_contents /last /mid /committed /copied /= lookup_insert_ne //.
      by rewrite lookup_insert_eq /= initialized_full.
    - exact (contents_output cfg mid ListPayload z later).
  Qed.
End Queue.
