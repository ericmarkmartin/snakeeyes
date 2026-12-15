From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Protocol Iteration IteratorObjects
  IteratorDispatch ExceptionFilter Indexed Collections ConsumeIterator ConsumeTrace IterableSet EffectLoop IterableScenario.
Import ListNotations.

Definition unrestricted (_ : world) (_ _ : obj) := True.
Definition legal p := admitted (constructor p) base.

Lemma open_identity p src w it after :
  open_stream (protocol p) src w (Returned it) after -> it = Iterator.
Proof.
  intros H. apply opens_at in H as [H _]. by destruct src,p; inversion H.
Qed.

Lemma active_identity p x it w :
  active (protocol p) (legal p) x it w -> it = Iterator.
Proof.
  intros H. unfold active in H. induction H.
  - destruct H as (src & before & _ & Hopen). eapply open_identity; exact Hopen.
  - exact IHreached.
Qed.

Lemma safe_consumer p : safety (protocol p) (legal p) has unrestricted.
Proof.
  split.
  - intros x it w H. by rewrite (active_identity _ _ _ _ H).
  - intros x it w key mid _ _. exact I.
Qed.

Definition rank (_ : obj * obj) (w : world) : nat := if first w then 1 else 0.
Lemma rank_step p x it w after :
  consume_step (protocol p) x it tt w (Returned (inl tt)) after ->
  (rank (x,it) after < rank (x,it) w)%nat.
Proof.
  intros H. inversion H as [key mid accepted last Hread Hinsert Hrelease| | | ]; subst.
  apply next_at in Hread as [Hread ->]. change (accept_item (protocol p) x key) with (script insert key) in Hinsert.
  apply (script_at _ _ _) in Hinsert as [Hinsert ->].
  change (ConsumeIterator.release_item (protocol p)) with release in Hrelease.
  unfold release in Hrelease. subst after.
  unfold normalized, raw, rank in *. destruct (first w).
  - injection Hread as ->. by constructor.
  - destruct p; try discriminate. injection Hread as ->. discriminate.
Qed.

Lemma rank_bound x it w : (rank (x,it) w < 2)%nat.
Proof. unfold rank. destruct (first w); repeat constructor. Qed.

Definition first_insert w :=
  Release Member None :: Hash Member :: Yield Member :: w.

Definition closing p w : response unit :=
  match p with
  | ReadFails =>
      (Raised ReadFailure, Release Iterator (Some ReadFailure) :: AdvanceFailed :: w)
  | InsertFails =>
      (Raised BadHash, Release Rejected (Some BadHash) :: Release Iterator (Some BadHash)
        :: Hash Rejected :: Yield Rejected :: w)
  | StopRaised =>
      (Returned tt, Release Iterator None :: ClearStop :: RaiseStop :: w)
  | _ => (Returned tt, Release Iterator None :: NaturalEnd :: w)
  end.

Definition start frozen (w : world) := Open :: Reserve frozen :: w.

Definition expected p frozen w : response obj :=
  match p with
  | Exhausted => (Raised NoMemory, Exhaustion :: w)
  | OpenFails => (Raised OpenError, Release Target (Some OpenError) :: start frozen w)
  | _ => match closing p (first_insert (start frozen w)) with
         | (Returned _,mid) => (Returned Target, Track frozen :: mid)
         | (Raised e,mid) => (Raised e, Release Target (Some e) :: mid)
         end
  end.

Lemma close_at p w :
  first w = false ->
  effect_at (drain (protocol p) Target Iterator) w (closing p w).1 (closing p w).2.
Proof.
  intros Hfirst. have Hnext := next_at p Iterator w.
  rewrite /normalized /raw Hfirst in Hnext. destruct p.
  - eapply end_at; [exact Hnext|done].
  - eapply end_at; [exact Hnext|done].
  - eapply read_error_at; [exact Hnext|done].
  - eapply store_error_at with
      (closed := Release Iterator (Some BadHash) :: Hash Rejected :: Yield Rejected :: w);
       [exact Hnext|apply (script_at insert Rejected)|done|done].
  - eapply end_at; [exact Hnext|done].
  - eapply end_at; [exact Hnext|done].
Qed.

Lemma drain_at p w :
  first w = true ->
  effect_at (drain (protocol p) Target Iterator) w
    (closing p (first_insert w)).1 (closing p (first_insert w)).2.
Proof.
  intros Hfirst. have Hnext := next_at p Iterator w.
  rewrite /normalized /raw Hfirst in Hnext.
  eapply advance_at with (after := first_insert w);
    [exact Hnext|apply (script_at insert Member)|done|].
  by apply close_at.
Qed.

Lemma called_at p frozen w :
  p <> OpenFails ->
  effect_at (consume (protocol p) Target Source) (Reserve frozen :: w)
    (closing p (first_insert (start frozen w))).1 (closing p (first_insert (start frozen w))).2.
Proof.
  intros Hphase. eapply chain_success_at with (value := Iterator) (mid := start frozen w).
  - have Hopen := opens_at p Source (Reserve frozen :: w).
    by destruct p; try contradiction; exact Hopen.
  - by apply drain_at.
Qed.

Lemma sealed_at p frozen w :
  forall after, sealed (constructor p) base frozen Target w after <->
    after = Track frozen :: w.
Proof.
  intros after. split; first by intros [H _].
  intros ->. split; first done. exists [Member]. by destruct frozen.
Qed.

Lemma scenario p frozen w :
  effect_at (set_call (model p) frozen (Some Source)) w
    (expected p frozen w).1 (expected p frozen w).2.
Proof.
  have Halloc := script_at (reserve p) frozen w.
  destruct p.
  - eapply alloc_error_at. exact Halloc.
  - eapply failure_at with (failed := start frozen w); [exact Halloc|done| |done].
    apply chain_error_at. exact (opens_at OpenFails Source (Reserve frozen :: w)).
  - eapply failure_at; [exact Halloc|done|exact (called_at ReadFails frozen w ltac:(done))|done].
  - eapply failure_at; [exact Halloc|done|exact (called_at InsertFails frozen w ltac:(done))|done].
  - eapply success_at; [exact Halloc|done|exact (called_at StopRaised frozen w ltac:(done))|].
    apply sealed_at.
  - eapply success_at; [exact Halloc|done|exact (called_at DirectEnd frozen w ltac:(done))|].
    apply sealed_at.
Qed.
