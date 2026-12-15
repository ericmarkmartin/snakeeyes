From Stdlib Require Import ssreflect ZArith.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch.

(* An implementation can distinguish a live registration that is safe
   to use from one whose fields have already been cleared. Waiting for a
   lock can change the shared world before the state becomes current. *)
Record thread_model (W Native T I D : Type) `{Countable Native, Countable T, Countable D} :=
  ThreadModel {
    lock_domain : I -> D;
    schedule_of : W -> schedule Native T I D;
    status_of : W -> I -> run_status;
    usable_state : W -> T -> I -> Prop;
    state_number : T -> Z;
    interpreter_number : I -> Z;
    detach_effect : worker_id Native -> T -> I -> W -> W -> Prop;
    while_waiting : worker_id Native -> T -> I -> W -> W -> Prop;
    attach_effect : worker_id Native -> T -> I -> W -> W -> Prop
  }.
Arguments thread_model _ _ _ _ _ {_ _ _ _ _ _}.
Arguments ThreadModel {W Native T I D _ _ _ _ _ _} _ _ _ _ _ _ _ _ _.
Arguments lock_domain {W Native T I D _ _ _ _ _ _} _.
Arguments schedule_of {W Native T I D _ _ _ _ _ _} _.
Arguments status_of {W Native T I D _ _ _ _ _ _} _.
Arguments usable_state {W Native T I D _ _ _ _ _ _} _.
Arguments state_number {W Native T I D _ _ _ _ _ _} _.
Arguments interpreter_number {W Native T I D _ _ _ _ _ _} _.
Arguments detach_effect {W Native T I D _ _ _ _ _ _} _.
Arguments while_waiting {W Native T I D _ _ _ _ _ _} _.
Arguments attach_effect {W Native T I D _ _ _ _ _ _} _.

Section Operations.
  Context {W I : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Local Notation domain := (lock_domain model).
  Local Notation project := (schedule_of model).
  Local Notation machine := (schedule Native T I D).
  Implicit Types (t : T) (i : I) (w after : W) (old next : option (T * I)).

  Definition usable_thread t i w :=
    coherent_schedule domain (project w) /\ outside_finalization (status_of model w i) /\
    usable_state model w t i /\ registered (project w) t worker i /\
    (0 <= state_number model t)%Z /\ (0 <= interpreter_number model i)%Z.

  Definition attached_thread t i w :=
    usable_thread t i w /\ running_state domain (project w) worker t i.

  Definition saved_state t i w :=
    usable_thread t i w /\ detached_worker (project w) worker.

  Definition save_step t i w after :=
    attached_thread t i w /\ detach_effect model worker t i w after /\
    release_thread domain worker t i (project w) (project after) /\ saved_state t i after.

  Definition attach_step t i w after :=
    saved_state t i w /\ attached_thread t i after /\
    exists ready, while_waiting model worker t i w ready /\ saved_state t i ready /\
      attach_effect model worker t i ready after /\
      acquire_thread domain (status_of model ready i) worker t i (project ready) (project after).

  Definition round_trip t i w after :=
    exists released, save_step t i w released /\ attach_step t i released after.

  Definition worker_has old w :=
    match old with
    | None => coherent_schedule domain (project w) /\ detached_worker (project w) worker
    | Some (t,i) => attached_thread t i w
    end.

  Definition can_swap old next w :=
    worker_has old w /\ match next with None => True | Some (t,i) => usable_thread t i w end.

  (* A non-null replacement detaches first, even on a self-swap. *)
  Definition swap_step old next w after :=
    can_swap old next w /\
    match old, next with
    | None, None => after = w
    | None, Some (t,i) => attach_step t i w after
    | Some (t,i), None => save_step t i w after
    | Some (t,i), Some (u,j) =>
        exists released, save_step t i w released /\ attach_step u j released after
    end.

  Lemma thread_queries t i w :
    attached_thread t i w ->
    current_thread (project w) worker = Some (Some t) /\
      state_interpreter (project w) t = Some i.
  Proof.
    intros (_ & Hcurrent & Hregistered & _).
    split; [by apply current_attached|apply interpreter_registered; by exists worker].
  Qed.

  Lemma saved_queries t i w :
    saved_state t i w ->
    current_thread (project w) worker = Some None /\
      state_interpreter (project w) t = Some i /\ unattached (project w) t.
  Proof.
    intros ((Hcoherent & _ & _ & Hregistered & _) & Hdetached).
    split; first by apply current_detached. split.
    - apply interpreter_registered. by exists worker.
    - by eapply registered_detached.
  Qed.

  Lemma swap_result old next w after :
    swap_step old next w after -> worker_has next after.
  Proof.
    destruct old as [[t i]|], next as [[u j]|]; simpl.
    - by intros (_ & r & _ & _ & Hafter & _).
    - by intros (_ & _ & _ & _ & (Hcoherent & _) & Hdetached).
    - by intros (_ & _ & Hafter & _).
    - by intros [[Hbefore _] ->].
  Qed.

  Lemma self_swap t i w after :
    swap_step (Some (t,i)) (Some (t,i)) w after <-> round_trip t i w after.
  Proof.
    split; first by intros [_ Hsteps].
    intros Hsteps. split; last done.
    destruct Hsteps as (released & (Hbefore & _) & _). split; first done. by destruct Hbefore.
  Qed.

  Lemma round_trip_current t i w after :
    round_trip t i w after -> attached_thread t i after /\
      current_thread (project after) worker = Some (Some t) /\
      state_interpreter (project after) t = Some i.
  Proof. intros (_ & _ & _ & Hcurrent & _). split; [done|by apply thread_queries]. Qed.

  Definition wait_gap (released ready : machine) :=
    released = ready \/ exists t i w w', released = project w /\ ready = project w' /\
      while_waiting model worker t i w w'.

  Lemma swap_projects old next w after :
    swap_step old next w after ->
    exists status, swap_thread domain wait_gap status worker old next (project w) (project after).
  Proof.
    destruct old as [[t i]|], next as [[u j]|]; simpl.
    - intros (_ & released & (_ & _ & Hrelease & _) & _ & _ & ready & Hgap & _ & _ & Hacquire).
      exists (status_of model ready j), (project released), (project ready).
      split; first done. split; last done. right. by exists u, j, released, ready.
    - intros (_ & _ & _ & Hrelease & _ & Hdetached).
      exists (status_of model w i), (project after), (project after).
      split; first done. split; [by left|done].
    - intros (((_ & Hdetached) & _) & _ & _ & ready & Hgap & _ & _ & Hacquire).
      exists (status_of model ready j), (project w), (project ready).
      split; first done. split; last done. right. by exists u, j, w, ready.
    - intros [[[_ Hdetached] _] ->].
      exists (RunStatus Serving Serving), (project w), (project w).
      split; first done. split; [by left|done].
  Qed.
End Operations.
