From Stdlib Require Import ZArith Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Metadata InterpreterShutdown ExitCallbacks.

(* Public flags at stable points in a serialized embedding. In the pinned
   runtime the finalizing pointer stays set after a completed shutdown.
   This observation does not imply a live interpreter or usable thread. *)
Inductive point := Fresh | Initialized | Finalizing.
Inductive query := IsInitialized | IsFinalizing.

Definition flag which at_point : Z :=
  match which, at_point with
  | IsInitialized, Initialized | IsFinalizing, Finalizing => 1
  | _, _ => 0
  end.

Definition indicator at_point : Z :=
  match at_point with Fresh => 0 | Finalizing => 1 | Initialized => 2 end.

Inductive mode (T I : Type) :=
| Dormant (was_finalized : bool) (settings : paths)
| Online (thread : T) (interpreter : I).
Arguments Dormant {T I} _ _.
Arguments Online {T I} _ _.

Definition observation {T I} (s : mode T I) :=
  match s with Dormant false _ => Fresh | Dormant true _ => Finalizing | Online _ _ => Initialized end.

Definition status (failed : bool) : Z := if failed then (-1)%Z else 0%Z.
Definition exit_code (requested : Z) (failed : bool) := if failed then 120%Z else requested.

(* The host supplies initialization, the main thread predicate, and
   primitive cleanup steps. Each step may change the runtime world.
   A returning startup is the safe subset of the void API. *)
Record embedding (W T I F : Type) := Embedding {
  flags : W -> point;
  path_state : W -> paths;
  boot : bool -> paths -> W -> T -> I -> W -> Prop;
  main_ready : T -> I -> W -> Prop;
  interpreter_exit : shutdown_ops W T I;
  stop_workers : T -> I -> W -> W -> Prop;
  flush_python : W -> bool -> W -> Prop;
  cleanup_modules : T -> I -> W -> W -> Prop;
  delete_main : T -> I -> W -> W -> Prop;
  callbacks : exit_model W F;
  close_host : W -> W -> Prop
}.
Arguments Embedding {W T I F} _ _ _ _ _ _ _ _ _ _ _.
Arguments flags {W T I F} _.
Arguments path_state {W T I F} _.
Arguments boot {W T I F} _.
Arguments main_ready {W T I F} _.
Arguments interpreter_exit {W T I F} _.
Arguments stop_workers {W T I F} _.
Arguments flush_python {W T I F} _.
Arguments cleanup_modules {W T I F} _.
Arguments delete_main {W T I F} _.
Arguments callbacks {W T I F} _.
Arguments close_host {W T I F} _.

Section Embedding.
  Context {W T I F : Type}.
  Variable m : embedding W T I F.
  Implicit Types (s next : mode T I) (t : T) (i : I) (w after : W) (failed signals : bool).

  Definition consistent s w :=
    flags m w = observation s /\
      match s with Dormant _ _ => True | Online t i => main_ready m t i w end.

  Definition startup signals settings w t i after :=
    boot m signals settings w t i after /\ consistent (Online t i) after.

  Definition initialize signals s w next after :=
    match s with
    | Dormant _ settings => exists t i, next = Online t i /\ startup signals settings w t i after
    | Online _ _ => next = s /\ after = w
    end.

  (* The initialized flag stays true through the last Python-level
     exit handler. The switch to finalizing precedes destructor calls. *)
  Definition early t i w after :=
    exists entered voted,
      before_exit_handlers (interpreter_exit m) t i w entered /\
      flags m entered = Initialized /\
      run_at_exit (interpreter_exit m) t i entered voted /\
      flags m voted = Initialized /\
      stop_workers m t i voted after /\ flags m after = Finalizing.

  (* A failure in either standard-stream pass sticks. Signals, GC,
     module cleanup and remaining subinterpreters run between passes.
     The errors do not skip disposal or the low-level callbacks. *)
  Definition late t i w failed after :=
    exists first second flushed cleaned last,
      flush_python m w first flushed /\ flags m flushed = Finalizing /\
      cleanup_modules m t i flushed cleaned /\ flags m cleaned = Finalizing /\
      flush_python m cleaned second last /\ flags m last = Finalizing /\
      failed = orb first second /\
      delete_main m t i last after /\ flags m after = Finalizing.

  Definition teardown t i w failed after :=
    exists stopped deleted drained,
      early t i w stopped /\ late t i stopped failed deleted /\
      drain (callbacks m) deleted drained /\ close_host m drained after /\
      flags m after = Finalizing.

  Definition finalize s w failed next after :=
    match s with
    | Dormant _ _ => failed = false /\ next = s /\ after = w
    | Online t i => teardown t i w failed after /\ next = Dormant true (path_state m after)
    end.

  Lemma after_init signals s w next after :
    consistent s w -> initialize signals s w next after ->
    consistent next after /\ exists t i, next = Online t i.
  Proof.
    destruct s as [stale settings|t i].
    - intros _ (t & i & -> & _ & Hready). split; first done. by exists t, i.
    - intros H [-> ->]. split; first done. by exists t, i.
  Qed.

  Lemma after_finalize s w failed next after :
    consistent s w -> finalize s w failed next after ->
    consistent next after /\ exists stale settings, next = Dormant stale settings.
  Proof.
    destruct s as [stale settings|t i].
    - intros H (_ & -> & ->). split; first done. by exists stale, settings.
    - intros _ [(stopped & deleted & drained & _ & _ & _ & _ & Hflags) ->].
      split; first done. by exists true, (path_state m after).
  Qed.

  Lemma already_initialized signals again s w next after :
    initialize signals s w next after -> initialize again next after next after.
  Proof.
    destruct s; first by intros (t & i & -> & _). by intros [-> _].
  Qed.

  Lemma already_finalized s w failed next after :
    finalize s w failed next after -> finalize next after false next after.
  Proof.
    destruct s; first by intros (_ & -> & _). by intros [_ ->].
  Qed.

  Lemma shutdown_prefix t i w after :
    early t i w after ->
    exists ready, shutdown (interpreter_exit m) t i w ready /\
      flags m ready = Initialized /\ stop_workers m t i ready after /\ flags m after = Finalizing.
  Proof.
    intros (entered & ready & Hpre & _ & Hrun & Hflags & Hstop & Hdone).
    exists ready. split; last done. by exists entered.
  Qed.

  Lemma flush_outcome t i w failed after :
    late t i w failed after -> exists first second flushed cleaned last,
      flush_python m w first flushed /\ cleanup_modules m t i flushed cleaned /\
      flush_python m cleaned second last /\ delete_main m t i last after /\
      (status failed = 0%Z <-> first = false /\ second = false) /\
      (status failed = (-1)%Z <-> first = true \/ second = true).
  Proof.
    intros (a & b & u & v & r & Hfirst & _ & Hclean & _ & Hlast & _ & -> & Hdel & _).
    exists a, b, u, v, r. do 4 (split; first done).
    destruct a, b; unfold status; simpl; intuition congruence.
  Qed.

  Lemma drained_before_close t i w failed after :
    teardown t i w failed after ->
    exists stopped deleted empty,
      early t i w stopped /\ late t i stopped failed deleted /\
      drain (callbacks m) deleted empty /\ exit_stack (callbacks m) empty = [] /\
      close_host m empty after.
  Proof.
    intros (a & b & c & H1 & H2 & Hd & Hclose & _).
    exists a,b,c. do 3 (split; first done). split; last done. by eapply drained.
  Qed.

  (* client_cycle starts without signal handlers. The repeated default
     initialization cannot change that choice or run startup again. *)
  Definition cycle settings w failed after :=
    exists t i active, startup false settings w t i active /\ teardown t i active failed after.

  Lemma cycle_steps stale settings w s active failed next after :
    initialize false (Dormant stale settings) w s active ->
    finalize s active failed next after ->
    cycle settings w failed after /\ next = Dormant true (path_state m after).
  Proof.
    intros (t & i & -> & Hstart) [Hdone Hnext].
    split; last done. by exists t,i,active.
  Qed.
End Embedding.
