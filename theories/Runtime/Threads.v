From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity.

(* A native worker can have several Python thread states but at most
   one attached at a time. Interpreters may share a lock domain or use
   independent domains. Scheduling policy and blocking are external. *)
Record thread_home (Native I : Type) := ThreadHome {
  thread_owner : worker_id Native;
  interpreter_id : I
}.
Arguments ThreadHome {Native I} _ _.
Arguments thread_owner {Native I} _.
Arguments interpreter_id {Native I} _.

Record schedule (Native T I D : Type) `{Countable Native, Countable T, Countable D} := Schedule {
  native_workers : gmap Native (worker_slot T);
  (* An absent key has never been used. Some None is a retired ID. *)
  thread_homes : gmap T (option (thread_home Native I));
  domain_owners : gmap D (option T)
}.
Arguments schedule _ _ _ _ {_ _ _ _ _ _}.
Arguments Schedule {Native T I D _ _ _ _ _ _} _ _ _.
Arguments native_workers {Native T I D _ _ _ _ _ _} _.
Arguments thread_homes {Native T I D _ _ _ _ _ _} _.
Arguments domain_owners {Native T I D _ _ _ _ _ _} _.

Section Scheduler.
  Context {I : Type} `{Countable Native, Countable T, Countable D}.
  Variable domain : I -> D.
  Implicit Types (s : schedule Native T I D) (w worker : worker_id Native)
    (t u : T) (i j : I) (d : D) (n : Native).

  Definition registered s t w i :=
    thread_homes s !! t = Some (Some (ThreadHome w i)).

  Definition detached_worker s w :=
    worker_at (native_workers s) w WorkerDetached.
  Definition current_state s w t :=
    worker_at (native_workers s) w (WorkerAttached t).
  Definition unattached s t := forall w, ~current_state s w t.

  Definition lock_free s d := domain_owners s !! d = Some None.
  Definition holds_lock s d t := domain_owners s !! d = Some (Some t).

  Definition running_state s w t i :=
    current_state s w t /\ registered s t w i /\ holds_lock s (domain i) t.

  (* Both directions matter. An attached worker has a valid state and
     lock, and a claimed lock has a corresponding attached worker. *)
  Definition coherent_schedule s :=
    (forall w t, current_state s w t -> exists i, running_state s w t i) /\
    (forall d t, holds_lock s d t -> exists w i, d = domain i /\ running_state s w t i).

  Lemma empty_schedule : coherent_schedule (Schedule ∅ ∅ ∅).
  Proof. split; intros; discriminate. Qed.

  Lemma registered_unique s t w worker i j :
    registered s t w i -> registered s t worker j -> w = worker /\ i = j.
  Proof. rewrite /registered. intros -> [= -> ->]. done. Qed.

  Lemma current_unique s w worker t u :
    native_id w = native_id worker -> current_state s w t -> current_state s worker u ->
    w = worker /\ t = u.
  Proof.
    intros Heq Ht Hu. destruct (slot_unique _ _ _ _ _ Heq Ht Hu) as [-> [= ->]]. done.
  Qed.

  Lemma detached_excludes_current s w worker t :
    detached_worker s w -> current_state s worker t -> native_id w ≠ native_id worker.
  Proof.
    intros Hd Ht Heq. destruct (slot_unique _ _ _ _ _ Heq Hd Ht) as [_ Hbad]. discriminate.
  Qed.

  Lemma state_single_owner s w worker t i j :
    running_state s w t i -> running_state s worker t j -> w = worker /\ i = j.
  Proof. intros (_ & Ht & _) (_ & Hu & _). by eapply registered_unique. Qed.

  Lemma domain_exclusion s w worker t u i j :
    domain i = domain j -> running_state s w t i -> running_state s worker u j ->
    w = worker /\ t = u /\ i = j.
  Proof.
    intros Heq (_ & Ht & Hlocked) (_ & Hu & Hlocked').
    rewrite /holds_lock Heq Hlocked' in Hlocked. injection Hlocked as ->.
    destruct (registered_unique _ _ _ _ _ _ Ht Hu) as [-> ->]. done.
  Qed.

  Lemma registered_detached s w t i :
    coherent_schedule s -> registered s t w i -> detached_worker s w -> unattached s t.
  Proof.
    intros [Hvalid _] Hreg Hid worker Ht.
    destruct (Hvalid _ _ Ht) as (j & _ & Hhome & _).
    destruct (registered_unique _ _ _ _ _ _ Hreg Hhome) as [-> _].
    exact (detached_excludes_current _ _ _ _ Hid Ht eq_refl).
  Qed.

  Definition can_attach status s w t i :=
    outside_finalization status /\ detached_worker s w /\ registered s t w i /\
      lock_free s (domain i).

  Definition attach_state s w t i :=
    Schedule (set_worker (native_workers s) w (WorkerAttached t))
      (thread_homes s) (<[domain i := Some t]> (domain_owners s)).

  Definition detach_state s w i :=
    Schedule (set_worker (native_workers s) w WorkerDetached)
      (thread_homes s) (<[domain i := None]> (domain_owners s)).

  Definition acquire_thread status w t i s after :=
    can_attach status s w t i /\ after = attach_state s w t i.
  Definition release_thread w t i s after :=
    running_state s w t i /\ after = detach_state s w i.

  Lemma stale_cannot_attach status s w t i :
    obsolete (native_workers s) w -> ~can_attach status s w t i.
  Proof.
    intros Hold (_ & Hid & _). apply (stale_worker_inactive _ _ Hold).
    exists WorkerDetached. split; [done|discriminate].
  Qed.

  Lemma attached_here s w t i :
    registered s t w i -> running_state (attach_state s w t i) w t i.
  Proof.
    intros Hreg. split; first by apply set_worker_here. split; first done.
    by rewrite /holds_lock /= lookup_insert_eq.
  Qed.

  Lemma released_here status s w t i :
    outside_finalization status -> running_state s w t i -> can_attach status (detach_state s w i) w t i.
  Proof.
    intros Hstatus (_ & Hreg & _). split; first done. split; first by apply set_worker_here.
    split; first done. by rewrite /lock_free /= lookup_insert_eq.
  Qed.

  Lemma restore_immediately s w t i :
    running_state s w t i -> attach_state (detach_state s w i) w t i = s.
  Proof.
    destruct s as [workers homes owners]. intros (Hcurrent & _ & Hlocked).
    rewrite /attach_state /detach_state /set_worker /= !insert_insert_eq.
    by rewrite !insert_id.
  Qed.

  Lemma release_immediately status s w t i :
    can_attach status s w t i -> detach_state (attach_state s w t i) w i = s.
  Proof.
    destruct s as [workers homes owners]. intros (_ & Hdetached & _ & Hfree).
    rewrite /attach_state /detach_state /set_worker /= !insert_insert_eq.
    by rewrite !insert_id.
  Qed.
  Lemma enter_frame status s w t i worker u j :
    can_attach status s w t i -> running_state s worker u j ->
    running_state (attach_state s w t i) worker u j.
  Proof.
    intros (_ & Hd & _ & Hfree) (Hworker & Hhome & Hlock).
    have Hne := detached_excludes_current _ _ _ _ Hd Hworker.
    have Hdiff : domain i ≠ domain j by intros Heq; rewrite /lock_free Heq Hlock in Hfree.
    split; first by apply set_worker_other. split; first done.
    by rewrite /holds_lock /= lookup_insert_ne.
  Qed.

  Lemma attach_coherent status s w t i :
    coherent_schedule s -> can_attach status s w t i -> coherent_schedule (attach_state s w t i).
  Proof.
    intros [Hattached Hlocked] Hcan. have Hrun := attached_here _ _ _ _ (proj1 (proj2 (proj2 Hcan))).
    split.
    - intros worker u Hworker.
      destruct (decide (native_id w = native_id worker)) as [Heq|Hne].
      + destruct (current_unique _ _ _ _ _ Heq (proj1 Hrun) Hworker) as [-> ->].
        by exists i.
      + apply (proj1 (set_worker_other _ _ _ _ _ Hne)) in Hworker.
        destruct (Hattached _ _ Hworker) as [j Hj]. exists j. by eapply enter_frame.
    - intros d u Hlock. rewrite /holds_lock /= in Hlock.
      apply lookup_insert_Some in Hlock as [[<- [= <-]]|[_ Hlock]].
      + by exists w, i.
      + destruct (Hlocked _ _ Hlock) as (worker & j & -> & Hj).
        exists worker, j. split; [done|by eapply enter_frame].
  Qed.

  Lemma leave_frame s w t i worker u j :
    running_state s w t i -> running_state s worker u j -> domain i ≠ domain j ->
    running_state (detach_state s w i) worker u j.
  Proof.
    intros Hrun Hother Hdiff.
    destruct Hrun as (Hc & Ht & _), Hother as (Hworker & Hu & Hlock).
    have Hne : native_id w ≠ native_id worker.
    { intros Heq. destruct (current_unique _ _ _ _ _ Heq Hc Hworker) as [-> ->].
      destruct (registered_unique _ _ _ _ _ _ Ht Hu) as [_ ->]. done. }
    split; first by apply set_worker_other. split; first done.
    by rewrite /holds_lock /= lookup_insert_ne.
  Qed.

  Lemma detach_coherent s w t i :
    coherent_schedule s -> running_state s w t i -> coherent_schedule (detach_state s w i).
  Proof.
    intros [Hattached Hlocked] Hrun. split.
    - intros worker u Hworker.
      have Hne : native_id w ≠ native_id worker.
      { eapply detached_excludes_current; last exact Hworker. apply set_worker_here. }
      apply (proj1 (set_worker_other _ _ _ _ _ Hne)) in Hworker.
      destruct (Hattached _ _ Hworker) as [j Hj]. exists j.
      eapply leave_frame; [exact Hrun|done|].
      intros Heq. destruct (domain_exclusion _ _ _ _ _ _ _ Heq Hrun Hj) as [-> _]. done.
    - intros d u Hlock. rewrite /holds_lock /= in Hlock.
      apply lookup_insert_Some in Hlock as [[_ Hbad]|[Hne Hlock]]; first discriminate.
      destruct (Hlocked _ _ Hlock) as (worker & j & -> & Hj).
      exists worker, j. split; [done|by eapply leave_frame].
  Qed.

  Lemma attach_advances status s w t i :
    can_attach status s w t i ->
    generations_advance (native_workers s) (native_workers (attach_state s w t i)).
  Proof.
    intros (_ & Hd & _). apply set_worker_advances. exists WorkerDetached. split; [done|discriminate].
  Qed.

  Lemma detach_advances s w t i :
    running_state s w t i ->
    generations_advance (native_workers s) (native_workers (detach_state s w i)).
  Proof.
    intros (Hc & _). apply set_worker_advances. exists (WorkerAttached t). split; [done|discriminate].
  Qed.
  (* Operations on inactive entries preserve the existing attachments. *)
  Lemma inactive_frame s s' :
    coherent_schedule s ->
    (forall worker t, current_state s' worker t <-> current_state s worker t) ->
    (forall d t, holds_lock s' d t <-> holds_lock s d t) ->
    (forall worker t i, current_state s worker t -> registered s t worker i ->
       registered s' t worker i) ->
    coherent_schedule s'.
  Proof.
    intros [Hattached Hlocked] Hcurrent Hlock Hhome. split.
    - intros w t Hw. apply Hcurrent in Hw. destruct (Hattached _ _ Hw) as (i & _ & Ht & Hd).
      exists i. split; first by apply Hcurrent. split; [by apply Hhome|by apply Hlock].
    - intros d t Hd. apply Hlock in Hd.
      destruct (Hlocked _ _ Hd) as (w & i & -> & Hw & Ht & _).
      exists w, i. split; first done. split; first by apply Hcurrent.
      split; [by apply Hhome|by apply Hlock].
  Qed.

  Definition add_worker s n :=
    Schedule (start_worker (native_workers s) n) (thread_homes s) (domain_owners s).

  Definition exit_worker s w :=
    Schedule (set_worker (native_workers s) w WorkerExited) (thread_homes s) (domain_owners s).

  Definition add_domain s d :=
    Schedule (native_workers s) (thread_homes s) (<[d := None]> (domain_owners s)).

  Definition record_thread s t (entry : option (thread_home Native I)) :=
    Schedule (native_workers s) (<[t := entry]> (thread_homes s)) (domain_owners s).

  Definition bind_thread s t w i := record_thread s t (Some (ThreadHome w i)).
  Definition retire_thread s t := record_thread s t None.

  Lemma add_worker_coherent s n :
    coherent_schedule s -> can_start_worker (native_workers s) n ->
    coherent_schedule (add_worker s n).
  Proof.
    intros Hschedule Hstart. eapply inactive_frame; [exact Hschedule| |done|done].
    intros worker t. rewrite /current_state /worker_at /= /start_worker /set_worker /=.
    destruct (decide (n = native_id worker)) as [->|Hne]; last by rewrite lookup_insert_ne.
    rewrite lookup_insert_eq. destruct Hstart as [Hnone|[g Hexit]];
      [rewrite Hnone|rewrite Hexit]; split; discriminate.
  Qed.

  Lemma exit_worker_coherent s w :
    coherent_schedule s -> detached_worker s w -> coherent_schedule (exit_worker s w).
  Proof.
    intros Hschedule Hd. eapply inactive_frame; [exact Hschedule| |done|done].
    intros worker t. rewrite /current_state /worker_at /= /set_worker.
    destruct (decide (native_id w = native_id worker)) as [<-|Hne]; last by rewrite lookup_insert_ne.
    rewrite lookup_insert_eq Hd. split; discriminate.
  Qed.

  Lemma add_domain_coherent s d :
    coherent_schedule s -> domain_owners s !! d = None -> coherent_schedule (add_domain s d).
  Proof.
    intros Hschedule Hnew. eapply inactive_frame; [exact Hschedule|done| |done].
    intros other t. rewrite /holds_lock /=.
    destruct (decide (d = other)) as [<-|Hne]; last by rewrite lookup_insert_ne.
    rewrite lookup_insert_eq Hnew. split; discriminate.
  Qed.

  Lemma record_thread_coherent s t entry :
    coherent_schedule s -> unattached s t -> coherent_schedule (record_thread s t entry).
  Proof.
    intros Hschedule Hfree. eapply inactive_frame; [exact Hschedule|done|done|].
    intros worker u i Hu Hreg. have Hne : t ≠ u by intros ->; exact (Hfree _ Hu).
    by rewrite /registered /= lookup_insert_ne.
  Qed.

  Lemma fresh_thread_unattached s t :
    coherent_schedule s -> thread_homes s !! t = None -> unattached s t.
  Proof.
    intros [Hattached _] Hfresh w Hrun. destruct (Hattached _ _ Hrun) as (i & _ & Hreg & _).
    rewrite /registered Hfresh in Hreg. discriminate.
  Qed.

  Lemma bound_here s t w i : registered (bind_thread s t w i) t w i.
  Proof. by rewrite /registered /= lookup_insert_eq. Qed.

  Lemma retired_thread_absent s t w i : ~ registered (retire_thread s t) t w i.
  Proof. rewrite /registered /= lookup_insert_eq. discriminate. Qed.

  (* Ordinary attachment follows the registration. Changing it is a
     distinct action with an implementation-specific authorization. *)
  Definition rebind_thread (allowed : T -> worker_id Native -> worker_id Native -> I -> Prop)
      status t w worker i s after :=
    outside_finalization status /\ registered s t w i /\ unattached s t /\
    active_worker (native_workers s) worker /\ allowed t w worker i /\
    after = bind_thread s t worker i.

  Lemma rebind_coherent allowed status t w worker i s after :
    coherent_schedule s -> rebind_thread allowed status t w worker i s after ->
    coherent_schedule after /\ registered after t worker i /\ unattached after t.
  Proof.
    intros Hschedule (_ & _ & Hfree & _ & _ & ->). split.
    - by apply record_thread_coherent.
    - split; [apply bound_here|done].
  Qed.

  Lemma recycled_number_needs_rebind status s w worker t i :
    registered s t w i -> generation w ≠ generation worker ->
    ~can_attach status s worker t i.
  Proof.
    intros Hold Hne (_ & _ & Hreg & _). destruct (registered_unique _ _ _ _ _ _ Hold Hreg)
      as [-> _]. done.
  Qed.
End Scheduler.
