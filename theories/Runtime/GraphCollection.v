From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Indexed
  Construction SequenceStorage SequenceProducts ArrayTransfer ArrayResize HintExample
  ArrayDrainExample ArraySchedule QueueSchedule.
Import ListNotations.

(* The runtime reserves candidate identities separately from the graph.
   A failure can return an unused reservation because the staged worker
   has not published any object at that identity. *)
Record collection_config (Id : Type) `{Countable Id} := CollectionConfig {
  operations : sequence_effects Id Id;
  source_id : Id;
  memory : Id;
  report : obj -> Id
}.
Arguments collection_config _ {_ _}.
Arguments CollectionConfig {Id _ _} _ _ _ _.
Arguments operations {Id _ _} _.
Arguments source_id {Id _ _} _.
Arguments memory {Id _ _} _.
Arguments report {Id _ _} _.

Record queue_state (Id : Type) `{Countable Id} := QueueState {
  graph : sequence_world Id;
  waiting : list Id;
  retained : list Id;
  spare : list Id
}.
Arguments queue_state _ {_ _}.
Arguments QueueState {Id _ _} _ _ _ _.
Arguments graph {Id _ _} _.
Arguments waiting {Id _ _} _.
Arguments retained {Id _ _} _.
Arguments spare {Id _ _} _.

Section Runtime.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Local Notation ops := (operations cfg).
  Local Notation src := (source_id cfg).
  Local Notation state := (queue_state Id).
  Implicit Types (w : state) (x y : Id) (k : array_kind) (f : failure)
    (n : Length.length_value maximum).

  Definition heap w := sequence_heap (graph w).

  Record safe w : Prop := Safe {
    source_live : live (heap w) src;
    source_opaque : payloads (graph w) !! src = None;
    classes : forall k, is_class (heap w) (family_class ops k);
    memory_live : live (heap w) (memory cfg);
    fault_live : forall e, live (heap w) (report cfg e);
    distinct : NoDup (spare w);
    available : forall y, y ∈ spare w -> heap w !! y = None
  }.

  Definition committed w k y later :=
    QueueState (copied ops (graph w) k y (waiting w)) [] (retained w) later.
  Definition cancelled w f n k :=
    QueueState (graph w) (unread f n k (waiting w))
      (held f n k (waiting w) ++ retained w) (spare w).

  Definition convert f n k : program state Id Id := λ w,
    match spare w with
    | [] => (Raised (memory cfg),w)
    | y :: later =>
        match forecast f n k (length (waiting w)) with
        | Some e => (Raised (report cfg e),cancelled w f n k)
        | None => (Returned y,committed w k y later)
        end
    end.

  Lemma fresh w y later :
    safe w -> spare w = y :: later -> heap w !! y = None.
  Proof.
    intros Hsafe Hspare. apply (available _ Hsafe).
    rewrite Hspare. by left.
  Qed.

  Lemma distinct_from_live w y x :
    heap w !! y = None -> live (heap w) x -> y ≠ x.
  Proof. intros Hfresh [entry Hrow] ->. by rewrite /object_at Hfresh in Hrow. Qed.

  Lemma safe_commit w k y later :
    safe w -> spare w = y :: later -> safe (committed w k y later).
  Proof.
    intros Hsafe Hspare. have Hfresh := fresh w y later Hsafe Hspare.
    destruct Hsafe as [Hsrc Hrow Hclass Hmemory Hreport Hdistinct Havailable].
    rewrite Hspare in Hdistinct,Havailable.
    apply NoDup_cons in Hdistinct as [Hne Htail].
    constructor.
    - by apply live_insert.
    - rewrite /committed /copied /= lookup_insert_ne; last exact Hrow.
      exact (distinct_from_live w y src Hfresh Hsrc).
    - intros kind. destruct (Hclass kind) as (c & bases & Hc & Hkind).
      exists c,bases. split; last done.
      rewrite /object_at /heap /committed /copied /= lookup_insert_ne; last exact Hc.
      exact (distinct_from_live w y _ Hfresh (ex_intro _ _ Hc)).
    - by apply live_insert.
    - intros e. apply live_insert. exact (Hreport e).
    - exact Htail.
    - intros z Hz. have Hother : y ≠ z by intros ->.
      rewrite /heap /committed /copied /= lookup_insert_ne //.
      apply Havailable. by right.
  Qed.

  Lemma safe_cancel w f n k : safe w -> safe (cancelled w f n k).
  Proof. by intros []; constructor. Qed.

  Lemma safe_after w f n k :
    safe w -> safe (convert f n k w).2.
  Proof.
    intros Hw. rewrite /convert. destruct (spare w) as [|y later] eqn:Hspare; first done.
    destruct (forecast _ _ _ _) as [e|]; [by apply safe_cancel|by apply safe_commit].
  Qed.

  Lemma occurrence_preserved w f n k x :
    safe w -> live (heap w) x ->
    heap (convert f n k w).2 !! x = heap w !! x /\
    payloads (graph (convert f n k w).2) !! x = payloads (graph w) !! x.
  Proof.
    intros Hw Hx. rewrite /convert. destruct (spare w) as [|y later] eqn:Hspare; first done.
    destruct (forecast _ _ _ _) as [e|]; first done.
    have Hother := distinct_from_live w y x (fresh w y later Hw Hspare) Hx.
    by rewrite /heap /committed /copied /= !lookup_insert_ne.
  Qed.

  Lemma result w f n k y after :
    convert f n k w = (Returned y,after) ->
    storage_contents k (graph after) y = Some (waiting w) /\
    waiting after = [] /\ retained after = retained w.
  Proof.
    rewrite /convert. destruct (spare w) as [|z later]; first discriminate.
    destruct (forecast _ _ _ _); first discriminate.
    intros [= <- <-]. split; last done.
    by eapply (public_contents ops); rewrite /= lookup_insert_eq.
  Qed.
End Runtime.
