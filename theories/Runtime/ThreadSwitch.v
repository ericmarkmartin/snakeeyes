From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads.

Section Queries.
  Context {I : Type} `{Countable Native, Countable T, Countable D}.
  Implicit Types (s : schedule Native T I D) (w : worker_id Native) (t : T) (i : I).

  (* The outer option checks the generation and worker lifetime.
     A known detached worker has a valid null current-state query. *)
  Definition current_thread s w : option (option T) :=
    match native_workers s !! native_id w with
    | Some slot =>
        if bool_decide (current_generation slot = generation w) then
          match worker_status slot with
          | WorkerDetached => Some None
          | WorkerAttached t => Some (Some t)
          | WorkerExited => None
          end
        else None
    | None => None
    end.

  Definition state_interpreter s t :=
    match thread_homes s !! t with
    | Some (Some home) => Some (interpreter_id home)
    | _ => None
    end.

  Lemma current_attached s w t :
    current_thread s w = Some (Some t) <-> current_state s w t.
  Proof.
    split.
    - rewrite /current_thread /current_state /worker_at.
      destruct (native_workers s !! native_id w) as [[g [|u|]]|]; try done;
        simpl; case_bool_decide as Heq; try discriminate.
      intros [= ->]. by rewrite Heq.
    - intros Ht. by rewrite /current_thread Ht /= bool_decide_true.
  Qed.

  Lemma current_detached s w :
    current_thread s w = Some None <-> detached_worker s w.
  Proof.
    split.
    - rewrite /current_thread /detached_worker /worker_at.
      destruct (native_workers s !! native_id w) as [[g [|u|]]|]; try done;
        simpl; case_bool_decide as Heq; try discriminate.
      by rewrite Heq.
    - intros Hd. by rewrite /current_thread Hd /= bool_decide_true.
  Qed.

  Lemma query_active s w value :
    current_thread s w = Some value -> active_worker (native_workers s) w.
  Proof.
    destruct value as [t|].
    - intros Hcurrent. apply current_attached in Hcurrent. exists (WorkerAttached t).
      split; [done|discriminate].
    - intros Hcurrent. apply current_detached in Hcurrent. exists WorkerDetached.
      split; [done|discriminate].
  Qed.

  Lemma obsolete_no_query s w :
    obsolete (native_workers s) w -> current_thread s w = None.
  Proof.
    intros Hold. destruct (current_thread s w) as [value|] eqn:Hquery; last done.
    exfalso. exact (stale_worker_inactive _ _ Hold (query_active _ _ _ Hquery)).
  Qed.

  Lemma interpreter_registered s t i :
    state_interpreter s t = Some i <-> exists w, registered s t w i.
  Proof.
    split.
    - rewrite /state_interpreter. destruct (thread_homes s !! t) as [[[w j]|]|] eqn:Hreg;
        try discriminate. intros [= <-]. by exists w.
    - intros (w & Hreg). by rewrite /state_interpreter Hreg.
  Qed.
End Queries.

Section Switch.
  Context {I : Type} `{Countable Native, Countable T, Countable D}.
  Variable domain : I -> D.
  Local Notation machine := (schedule Native T I D).
  Implicit Types (s after : machine) (w : worker_id Native) (old next : option (T * I)).

  Definition save_current w old s after :=
    match old with
    | None => detached_worker s w /\ after = s
    | Some (t,i) => release_thread domain w t i s after
    end.

  Definition restore_current status w next s after :=
    match next with
    | None => detached_worker s w /\ after = s
    | Some (t,i) => acquire_thread domain status w t i s after
    end.

  (* A switch can lose the old lock before acquiring the next one.
     Interfering threads are allowed to run in the gap. *)
  Variable gap : machine -> machine -> Prop.

  Definition swap_thread status w old next s after :=
    exists released ready, save_current w old s released /\ gap released ready /\
      restore_current status w next ready after.

  Lemma save_observations w old s after :
    save_current w old s after ->
    current_thread s w = Some (fst <$> old) /\ detached_worker after w.
  Proof.
    destruct old as [[t i]|].
    - intros [(Hcurrent & _) ->]. split; [by apply current_attached|by apply set_worker_here].
    - intros [Hd ->]. split; [by apply current_detached|done].
  Qed.

  Lemma restore_observations status w next s after :
    restore_current status w next s after ->
    detached_worker s w /\ current_thread after w = Some (fst <$> next).
  Proof.
    destruct next as [[t i]|].
    - intros [(_ & Hd & Hreg & _) ->]. split; first done.
      apply current_attached. exact (proj1 (attached_here domain _ _ _ _ Hreg)).
    - intros [Hd ->]. split; [done|by apply current_detached].
  Qed.

  Lemma swap_observations status w old next s after :
    swap_thread status w old next s after ->
    current_thread s w = Some (fst <$> old) /\ current_thread after w = Some (fst <$> next).
  Proof.
    intros (released & ready & Hsave & _ & Hrestore).
    split; [exact (proj1 (save_observations _ _ _ _ Hsave))|
            exact (proj2 (restore_observations _ _ _ _ _ Hrestore))].
  Qed.

  Lemma swap_coherent status w old next s after :
    (forall a b, coherent_schedule domain a -> gap a b -> coherent_schedule domain b) ->
    coherent_schedule domain s -> swap_thread status w old next s after ->
    coherent_schedule domain after.
  Proof.
    intros Hgap Hstart (released & ready & Hsave & Hstep & Hrestore).
    have Hreleased : coherent_schedule domain released.
    { destruct old as [[t i]|]; destruct Hsave as [Hr ->]; last done.
      by eapply detach_coherent. }
    have Hready := Hgap _ _ Hreleased Hstep.
    destruct next as [[t i]|]; destruct Hrestore as [Ha ->]; last done.
    by eapply attach_coherent.
  Qed.
End Switch.

Lemma swap_self {I : Type} `{Countable Native, Countable T, Countable D} (domain : I -> D)
    status (s : schedule Native T I D) w t i :
  outside_finalization status -> running_state domain s w t i ->
  swap_thread domain eq status w (Some (t,i)) (Some (t,i)) s s.
Proof.
  intros Hstatus Hrun. exists (detach_state domain s w i), (detach_state domain s w i).
  split; first done. split; first done. split.
  - by apply released_here.
  - symmetry. by apply restore_immediately.
Qed.
