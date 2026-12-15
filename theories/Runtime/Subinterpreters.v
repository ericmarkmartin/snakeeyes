From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result ThreadIdentity Threads ThreadSwitch
  ThreadAPI StateLifecycle InterpreterShutdown.
Require SnakeEyes.Runtime.Audit.

(* Pinned shared-GIL legacy constructor. A parent with another lock
   domain can still create a child sharing the main interpreter's GIL. *)
Record subinterpreter_model (W T I : Type) := SubinterpreterModel {
  main_id : I;
  legacy_safe : T -> I -> W -> Prop;
  disable_gil_check : W -> W -> Prop;
  configure_child : I -> W -> W -> Prop;
  initialize_child : T -> I -> W -> W -> Prop;
  frameless : T -> W -> Prop;
  shutdown_safe : T -> I -> W -> Prop;
  shutdown_hooks : shutdown_ops W T I;
  mark_finalizing : T -> I -> W -> W -> Prop;
  finish_modules : T -> I -> W -> W -> Prop;
  finish_types : T -> I -> W -> W -> Prop;
  (* A promised survivor must remain usable across shutdown callbacks.
     This permits teardown to invalidate unrelated suspended states. *)
  preserve_parent : T -> I -> I -> W -> Prop
}.
Arguments SubinterpreterModel {W T I} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments main_id {W T I} _.
Arguments legacy_safe {W T I} _.
Arguments disable_gil_check {W T I} _.
Arguments configure_child {W T I} _.
Arguments initialize_child {W T I} _.
Arguments frameless {W T I} _.
Arguments shutdown_safe {W T I} _.
Arguments shutdown_hooks {W T I} _.
Arguments mark_finalizing {W T I} _.
Arguments finish_modules {W T I} _.
Arguments finish_types {W T I} _.
Arguments preserve_parent {W T I} _.

Section Subinterpreters.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable sub : subinterpreter_model W T I.
  Local Notation project := (schedule_of model).
  Local Notation domain := (lock_domain model).
  Implicit Types (t u : T) (i j : I) (w after : W).

  Definition can_create_child t i w :=
    may_create model worker ops t i w /\ legacy_safe sub t i w.

  (* The creation audit runs in the parent before detachment. *)
  Definition allocate_child t i w j after :=
    exists prepared raw, disable_gil_check sub w prepared /\
      new_interpreter_step model worker ops t i prepared j raw /\
      save_step model worker t i raw after.

  Definition start_child j w u after :=
    exists configured bound current,
      configure_child sub j w configured /\
      thread_homes (project configured) !! u = None /\
      new_state ops j configured (Some u) bound /\
      project bound = bind_thread (project configured) u worker j /\
      attach_step model worker u j bound current /\
      initialize_child sub u j current after.

  Definition suspended t i j w :=
    i <> j /\ phase ops w i = Some ReadyInterpreter /\ usable_thread model worker t i w.

  Definition child_current u j w :=
    j <> main_id sub /\ active model worker ops u j w /\ frameless sub u w.

  Definition create_child t i w u j after :=
    (exists released, allocate_child t i w j released /\ start_child j released u after) /\
    domain j = domain (main_id sub) /\ suspended t i j after /\ child_current u j after.

  (* Additional threads can still be present on entry. The check for
     the last thread occurs after threading, pending and atexit work. *)
  Definition can_end_child u j w := child_current u j w /\ shutdown_safe sub u j w.

  Definition last_thread u j w :=
    running_state domain (project w) worker u j /\
      forall t, state_interpreter (project w) t = Some j -> t = u.

  Definition clear_child u j w after :=
    exists marked modules imports audited cleared,
      mark_finalizing sub u j w marked /\ finish_modules sub u j marked modules /\
      clear_imports ops j modules imports /\ clear_audit ops imports audited /\
      clear_interpreter_fields ops j audited cleared /\ finish_types sub u j cleared after /\
      phase ops after j = Some ClearedInterpreter /\ running_state domain (project after) worker u j.

  Definition child_retired u j after :=
    coherent_schedule domain (project after) /\ detached_worker (project after) worker /\
    phase ops after j = Some RetiredInterpreter /\ no_threads model j after /\
    thread_homes (project after) !! u = Some None.

  Definition end_child u j w after :=
    (exists checked cleared, shutdown (shutdown_hooks sub) u j w checked /\
      last_thread u j checked /\ clear_child u j checked cleared /\
      delete_interpreter ops j cleared after) /\
    child_retired u j after /\
    forall t i, suspended t i j w -> preserve_parent sub t i j w ->
      phase ops after i = Some ReadyInterpreter /\ usable_thread model worker t i after.

  (* A narrow sufficient profile for a client which immediately ends
     its new child and then explicitly restores the saved parent. *)
  Definition can_visit t i w :=
    can_create_child t i w /\
    forall u j entered, create_child t i w u j entered ->
      last_thread u j entered /\ shutdown_safe sub u j entered /\ preserve_parent sub t i j entered.

  Definition visit_child t i w u j after :=
    exists entered detached, create_child t i w u j entered /\
      end_child u j entered detached /\ attach_step model worker t i detached after.

  Definition visit t i w after := exists u j, visit_child t i w u j after.

  Lemma child_creation_audit t i w u j after :
    create_child t i w u j after ->
    exists prepared audited, disable_gil_check sub w prepared /\
      Audit.empty (audit_hooks ops) create_event None prepared (Returned tt) audited.
  Proof.
    intros [(released & (prepared & raw & Hdisable & ((audited & Haudit & _) & _) & _) & _) _].
    by exists prepared, audited.
  Qed.

  Lemma child_distinct t i w u j after :
    create_child t i w u j after -> t <> u /\ i <> j /\ unattached (project after) t.
  Proof.
    intros (_ & _ & (Hne & _ & Hcoh & _ & _ & Hparent & _) & _ &
      ((_ & Hcurrent & Hchild & _) & _) & _).
    have Htu : t <> u.
    { intros ->. by apply Hne; exact (proj2 (registered_unique _ _ _ _ _ _ Hparent Hchild)). }
    split; first done. split; first done. intros other Hrun.
    destruct (proj1 Hcoh _ _ Hrun) as (k & _ & Hhome & _).
    destruct (registered_unique _ _ _ _ _ _ Hparent Hhome) as [-> _].
    exact (Htu (proj2 (current_unique _ _ _ _ _ eq_refl Hrun Hcurrent))).
  Qed.

  Lemma last_after_callbacks u j w after :
    end_child u j w after ->
    exists ready checked,
      before_exit_handlers (shutdown_hooks sub) u j w ready /\
      run_at_exit (shutdown_hooks sub) u j ready checked /\ last_thread u j checked.
  Proof.
    intros [(checked & cleared & (ready & Hbefore & Hexit) & Hlast & _) _].
    by exists ready, checked.
  Qed.

  Lemma child_deleted u j w after :
    end_child u j w after ->
    current_thread (project after) worker = Some None /\
    state_interpreter (project after) u = None /\ (forall t, ~active model worker ops t j after).
  Proof.
    intros (_ & (_ & Hdetached & Hgone & _ & Hretired) & _).
    split; first by apply current_detached. split.
    - by rewrite /state_interpreter Hretired.
    - intros t [_ Hready]. congruence.
  Qed.

  Lemma visit_can_end t i w u j entered :
    can_visit t i w -> create_child t i w u j entered -> can_end_child u j entered.
  Proof.
    intros [_ Hsafe] Hcreate. destruct (Hsafe _ _ _ Hcreate) as (_ & Hshutdown & _).
    by destruct Hcreate as (_ & _ & _ & Hcurrent).
  Qed.

  Lemma parent_saved t i w u j entered detached :
    can_visit t i w -> create_child t i w u j entered -> end_child u j entered detached ->
    saved_state model worker t i detached.
  Proof.
    intros [_ Hsafe] Hcreate (_ & (_ & Hdetached & _) & Hpreserve).
    destruct (Hsafe _ _ _ Hcreate) as (_ & _ & Hkeep).
    destruct Hcreate as (_ & _ & Hparent & _).
    split; last done. exact (proj2 (Hpreserve t i Hparent Hkeep)).
  Qed.

  Lemma parent_restored t i w after :
    visit t i w after -> attached_thread model worker t i after /\
      current_thread (project after) worker = Some (Some t) /\
      state_interpreter (project after) t = Some i.
  Proof.
    intros (u & j & entered & detached & _ & _ & _ & Hattached & _).
    split; first done. by apply thread_queries.
  Qed.
End Subinterpreters.
