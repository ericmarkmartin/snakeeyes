From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads NativeThreads.

(* A successful pthread ID is converted to unsigned long. The target
   may separately justify reserving the all-ones value for failure. *)
Inductive id_profile := ReservedFailure | MayAliasFailure.
Definition invalid_thread_id := (2 ^ 64 - 1)%Z.

Section Identifiers.
  Context {Native : Type}.
  Variable ident : worker_id Native -> Z.
  Implicit Types (out : option (worker_id Native)).

  Definition reported_id out := match out with None => invalid_thread_id | Some w => ident w end.
  Definition reportable profile out :=
    match out with
    | None => True
    | Some w => (0 <= ident w <= invalid_thread_id)%Z /\
        (profile = ReservedFailure -> ident w <> invalid_thread_id)
    end.

  Lemma failure_code out :
    reportable ReservedFailure out -> reported_id out = invalid_thread_id <-> out = None.
  Proof. destruct out as [w|]; simpl; [intros [_ H]; specialize (H eq_refl); split; [contradiction|discriminate]|done]. Qed.

  Lemma different_code out :
    reported_id out <> invalid_thread_id -> exists w, out = Some w /\ reported_id out = ident w.
  Proof. destruct out as [w|]; [intros _; by exists w|done]. Qed.
End Identifiers.

Definition launch_ident {W Native I} (ops : native_threads W Native I) w :=
  identity ops w ThreadIdent.

Section Registration.
  Context {I : Type} `{Countable Native, Countable T, Countable D}.
  Implicit Types (s after : schedule Native T I D)
    (parent w : worker_id Native) (out : option (worker_id Native)).

  (* The registration step precedes a successful report. Any number
     of other worker steps may intervene before the starter returns. *)
  Definition register_launch s parent out after :=
    active_worker (native_workers s) parent /\
    match out with
    | None => after = s
    | Some w =>
        can_start_worker (native_workers s) (native_id w) /\
        next_worker (native_workers s) (native_id w) = w /\
        after = add_worker s (native_id w)
    end.

  Lemma launch_detached s parent w after :
    register_launch s parent (Some w) after -> detached_worker after w.
  Proof.
    intros (_ & _ & Hnext & ->).
    have Hstep := worker_started (native_workers s) (native_id w).
    by rewrite Hnext in Hstep.
  Qed.

  Lemma launch_distinct s parent w after :
    register_launch s parent (Some w) after -> native_id parent <> native_id w.
  Proof.
    intros ((mode & Hhere & Hlive) & Hcan & _) Hsame.
    rewrite /worker_at Hsame in Hhere. destruct Hcan as [Hnone|[g Hgone]]; congruence.
  Qed.

  Lemma launch_parent s parent out after :
    register_launch s parent out after -> active_worker (native_workers after) parent.
  Proof.
    destruct out as [w|]; last by intros [Hp ->].
    intros Hlaunch. have Hne := launch_distinct _ _ _ _ Hlaunch.
    destruct Hlaunch as ((mode & Hhere & Hlive) & _ & _ & ->).
    exists mode. split; last done. rewrite /worker_at /= /start_worker /set_worker /=.
    rewrite lookup_insert_ne; done.
  Qed.

  Lemma launch_coherent domain s parent out after :
    coherent_schedule domain s -> register_launch s parent out after ->
    coherent_schedule domain after.
  Proof.
    destruct out; last by intros Hvalid [_ ->].
    intros Hvalid (_ & Hcan & _ & ->). by apply add_worker_coherent.
  Qed.

  Definition stop_step s w after := detached_worker s w /\ after = exit_worker s w.

  Lemma stop_obsolete s w after :
    stop_step s w after -> obsolete (native_workers after) w.
  Proof. intros [_ ->]. by apply exited_obsolete. Qed.

  Lemma early_finish s parent w after :
    register_launch s parent (Some w) after ->
    stop_step after w (exit_worker after w) /\
    ~ active_worker (native_workers (exit_worker after w)) w /\
    active_worker (native_workers (exit_worker after w)) parent.
  Proof.
    intros Hlaunch. have Hne := launch_distinct _ _ _ _ Hlaunch.
    split; first by split; [eapply launch_detached|].
    split; first by apply stale_worker_inactive, exited_obsolete.
    destruct (launch_parent _ _ _ _ Hlaunch) as (mode & Hhere & Hlive).
    exists mode. split; last done. rewrite /worker_at /= /set_worker.
    rewrite lookup_insert_ne; done.
  Qed.
End Registration.
