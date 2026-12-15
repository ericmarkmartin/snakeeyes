From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Indexed
  Collections SequenceIterator SequenceStorage SequenceProducts GraphTuple HintExample
  ArrayDrainExample ArraySchedule GraphCollection GraphCollectionAPI Remainder SnapshotIndex SnapshotRetirement.

(* This read implementation reports an existing exception object and
   keeps the rest of the world unchanged. The public contracts allow
   more general effects, including allocation of a new exception. *)
Record index_reserve {Id : Type} `{Countable Id} (cfg : collection_config Id) :=
  IndexReserve {
    index_id : Id;
    index_live : forall w, safe cfg w -> live (heap w) index_id;
    exact_miss : forall g e after,
      on_index_error (operations cfg) OutOfBounds g e after <-> e = index_id /\ after = g
  }.
Arguments index_id {Id _ _ cfg} _.
Arguments index_live {Id _ _ cfg} _ _ _.
Arguments exact_miss {Id _ _ cfg} _ _ _ _.

Section Read.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Local Notation table := (storage cfg).
  Local Notation state := (queue_state Id).
  Implicit Types (w : state) (x y : Id) (k : array_kind) (xs : list Id) (i : Z).

  (* Distinguish an unknown row from a known miss. *)
  Definition probe k w (args : Id * Z) :=
    (λ xs, at_index xs args.2) <$> contents table k w args.1.

  Lemma probe_at k w x xs i :
    contents table k w x = Some xs -> probe k w (x,i) = Some (at_index xs i).
  Proof. intros Hrow. unfold probe. cbn [fst snd]. by rewrite Hrow. Qed.

  Lemma contents_live k w x xs :
    consistent (graph w) -> heap_closed (heap w) ->
    contents table k w x = Some xs -> items_live (graph w) xs.
  Proof.
    intros Hconsistent Hclosed.
    change (storage_contents k (graph w) x = Some xs -> items_live (graph w) xs).
    rewrite /storage_contents.
    destruct (payloads (graph w) !! x) as [[h phase]|] eqn:Hrow; last discriminate.
    have Hlive := stored_slots_live _ _ _ _ Hclosed (Hconsistent x h phase Hrow).
    destruct k, (phase_kind phase); try discriminate; intros Hfull;
      apply initialized_exact in Hfull; rewrite Hfull in Hlive; by apply full_slots_live.
  Qed.

  Lemma visible_exact k w x :
    exact cfg k w x = true -> exists xs, contents table k w x = Some xs.
  Proof.
    rewrite /exact. destruct (payloads (graph w) !! x) as [[h phase]|] eqn:Hrow;
      last discriminate. destruct phase as [family slots|family xs]; first discriminate.
    destruct k,family; try discriminate; intros _; exists xs;
      by eapply (public_contents (operations cfg)).
  Qed.

  Variable reserve : index_reserve cfg.
  Local Notation exc := (index_id reserve).

  Lemma failure_exact w e after :
    index_failure table OutOfBounds w e after <-> e = exc /\ after = w.
  Proof.
    destruct w as [g xs saved later], after as [g' xs' saved' later'].
    rewrite /storage /= /same_queue /= (exact_miss reserve). split.
    - by intros [[-> [-> ->]] [-> ->]].
    - intros [-> Heq]. by injection Heq as -> -> -> ->.
  Qed.

  Lemma read_exact xs w i out after :
    array_read table xs w i out after <->
      out = tuple_answer exc (at_index xs i) /\ after = w.
  Proof.
    split.
    - intros Hread. destruct Hread as [y Hy|e after Hy Hfail]; first by rewrite Hy.
      apply failure_exact in Hfail as [-> ->]. by rewrite Hy.
    - intros [-> ->]. destruct (at_index xs i) as [y|] eqn:Hy.
      + by apply ReadHit.
      + apply ReadMiss; first done. by apply failure_exact.
  Qed.

  Variable f : failure.
  Variable n : Length.length_value maximum.
  Local Notation step := (convert cfg f n ListPayload).

  (* The index is selected only after the whole list is built. A late
     failure overrides any item that was available in the input prefix. *)
  Definition evaluate w i :=
    let reply := step w in
    (match reply.1 with
     | Returned _ => tuple_answer exc (at_index (waiting w) i)
     | Raised e => Raised e
     end,reply.2).

  (* A collector may reclaim only an actually published list. If
     conversion failed, preserve its exact error world instead. *)
  Definition retired_world w :=
    let reply := step w in
    match reply.1 with
    | Returned x => reclaim reply.2 x
    | Raised _ => reply.2
    end.

  Lemma after_conversion w x mid i :
    step w = (Returned x,mid) ->
    evaluate w i = (tuple_answer exc (at_index (waiting w) i),mid) /\
    retired_world w = reclaim mid x.
  Proof. intros Hstep. by rewrite /evaluate /retired_world Hstep. Qed.

  Lemma conversion_failed w e after i :
    step w = (Raised e,after) ->
    evaluate w i = (Raised e,after) /\ retired_world w = after.
  Proof. intros Hstep. by rewrite /evaluate /retired_world Hstep. Qed.

  Variable base : collection_model state Id Id.
  Local Notation m := (GraphCollectionAPI.model cfg base f n).
  Local Notation src := (source_id cfg).

  Lemma computed w i :
    safe cfg w ->
    readable m src i w /\
    effect_at (snapshot_at m Remainder.inert src i) w (evaluate w i).1 (evaluate w i).2.
  Proof.
    intros Hsafe.
    have Hfirst := conversion cfg base f n ListPayload w Hsafe.
    rewrite /evaluate. destruct (step w) as [[x|e] mid] eqn:Hstep.
    - have Hrow := proj1 (GraphCollection.result cfg w f n ListPayload x mid Hstep).
      destruct (at_index (waiting w) i) as [y|] eqn:Hi.
      + exact (returned table (collect_call m SequenceList) Remainder.inert src i w x mid
          (waiting w) y mid Hfirst Hrow Hi (λ _, iff_refl _)).
      + exact (rejected table (collect_call m SequenceList) Remainder.inert src i w x mid
          (waiting w) exc mid mid Hfirst Hrow Hi (failure_exact mid) (λ _, iff_refl _)).
    - exact (stopped table (collect_call m SequenceList) Remainder.inert src i w e mid Hfirst).
  Qed.
End Read.
