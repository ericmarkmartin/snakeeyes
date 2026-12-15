From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap.

(* A running interval covers the process and the chosen interpreter.
   A contract requiring this evidence says nothing about what happens
   to a caller racing shutdown without it. *)
Inductive execution_stage := Serving | Finalizing | Finalized.
Record run_status := RunStatus {
  process_stage : execution_stage;
  interpreter_stage : execution_stage
}.

Definition outside_finalization status :=
  process_stage status = Serving /\ interpreter_stage status = Serving.

(* A logical worker identifies one lifetime of a native thread. The
   native number alone can be recycled, and the generation is proof
   metadata that a particular runtime need not store. *)
Record worker_id (Native : Type) := Worker {
  native_id : Native;
  generation : nat
}.
Arguments Worker {Native} _ _.
Arguments native_id {Native} _.
Arguments generation {Native} _.

Global Instance worker_decision `{EqDecision Native} : EqDecision (worker_id Native).
Proof. solve_decision. Defined.

Global Instance worker_countable `{Countable Native} : Countable (worker_id Native).
Proof.
  refine (inj_countable' (λ w, (native_id w, generation w))
    (λ p, Worker p.1 p.2) _). by intros [].
Qed.

Inductive worker_mode (T : Type) :=
| WorkerDetached
| WorkerAttached (state : T)
| WorkerExited.
Arguments WorkerDetached {T}.
Arguments WorkerAttached {T} _.
Arguments WorkerExited {T}.

Record worker_slot (T : Type) := WorkerSlot {
  current_generation : nat;
  worker_status : worker_mode T
}.
Arguments WorkerSlot {T} _ _.
Arguments current_generation {T} _.
Arguments worker_status {T} _.

Section Registry.
  Context {T : Type} `{Countable Native}.
  Implicit Types (ws : gmap Native (worker_slot T)) (w : worker_id Native)
    (n : Native) (mode : worker_mode T).

  Definition worker_at ws w mode :=
    ws !! native_id w = Some (WorkerSlot (generation w) mode).

  Definition active_worker ws w := exists mode, worker_at ws w mode /\ mode ≠ WorkerExited.

  Definition set_worker ws w mode :=
    <[native_id w := WorkerSlot (generation w) mode]> ws.

  Definition can_start_worker ws n :=
    ws !! n = None \/ exists g, ws !! n = Some (WorkerSlot g WorkerExited).

  Definition next_worker ws n :=
    Worker n (match ws !! n with
              | None => 0
              | Some slot => S (current_generation slot)
              end).

  Definition start_worker ws n := set_worker ws (next_worker ws n) WorkerDetached.

  Definition obsolete ws w :=
    exists g mode, ws !! native_id w = Some (WorkerSlot g mode) /\
      (generation w < g \/ (generation w = g /\ mode = WorkerExited)).

  Definition generations_advance ws ws' :=
    forall w, obsolete ws w -> obsolete ws' w.

  Lemma generation_steps ws ws' ws'' :
    generations_advance ws ws' -> generations_advance ws' ws'' -> generations_advance ws ws''.
  Proof. intros Hfirst Hsecond w Hold. by apply Hsecond, Hfirst. Qed.

  Lemma stale_worker_inactive ws w : obsolete ws w -> ~ active_worker ws w.
  Proof.
    intros (g & mode & Hslot & Hpast) (now & Hnow & Hlive).
    unfold worker_at in Hnow. rewrite Hslot in Hnow. injection Hnow as -> ->.
    destruct Hpast as [Hbad|[_ Hbad]]; [lia|contradiction].
  Qed.

  Lemma slot_unique ws w w' mode mode' :
    native_id w = native_id w' -> worker_at ws w mode -> worker_at ws w' mode' ->
    w = w' /\ mode = mode'.
  Proof.
    destruct w as [n g], w' as [n' g']. rewrite /worker_at /=. intros -> Hnow Hnext.
    rewrite Hnow in Hnext. injection Hnext as -> ->. done.
  Qed.

  Lemma set_worker_here ws w mode : worker_at (set_worker ws w mode) w mode.
  Proof. by rewrite /worker_at /set_worker lookup_insert_eq. Qed.

  Lemma set_worker_other ws w w' mode mode' :
    native_id w ≠ native_id w' ->
    worker_at (set_worker ws w mode) w' mode' <-> worker_at ws w' mode'.
  Proof. intros Hne. by rewrite /worker_at /set_worker lookup_insert_ne. Qed.

  Lemma set_worker_advances ws w mode :
    active_worker ws w -> generations_advance ws (set_worker ws w mode).
  Proof.
    intros (prior & Hprior & Hactive) old (g & m & Hslot & Hpast).
    destruct (decide (native_id w = native_id old)) as [Heq|Hne].
    - rewrite /worker_at Heq Hslot in Hprior. injection Hprior as -> ->.
      exists (generation w), mode. rewrite /set_worker Heq lookup_insert_eq. split; first done.
      destruct Hpast as [Hlt|[_ Hbad]]; [by left|contradiction].
    - exists g, m. by rewrite /set_worker lookup_insert_ne.
  Qed.

  Lemma exited_obsolete ws w : obsolete (set_worker ws w WorkerExited) w.
  Proof.
    exists (generation w), WorkerExited. rewrite /set_worker lookup_insert_eq. split; [done|by right].
  Qed.

  Lemma worker_started ws n : worker_at (start_worker ws n) (next_worker ws n) WorkerDetached.
  Proof. by apply set_worker_here. Qed.

  Lemma start_advances ws n : generations_advance ws (start_worker ws n).
  Proof.
    intros w (g & mode & Hslot & Hpast).
    destruct (decide (n = native_id w)) as [->|Hne].
    - exists (S g), WorkerDetached. rewrite /start_worker /set_worker /next_worker Hslot /=
        lookup_insert_eq. split; first done. left. lia.
    - exists g, mode. by rewrite /start_worker /set_worker /= lookup_insert_ne.
  Qed.

  Lemma reused_worker ws w :
    worker_at ws w WorkerExited ->
    next_worker ws (native_id w) = Worker (native_id w) (S (generation w)) /\
      ~ active_worker (start_worker ws (native_id w)) w.
  Proof.
    intros Hexit. split.
    - by rewrite /next_worker Hexit.
    - apply stale_worker_inactive, start_advances. exists (generation w), WorkerExited.
      split; [done|by right].
  Qed.
End Registry.
