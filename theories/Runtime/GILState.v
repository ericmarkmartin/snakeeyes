From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch.

(* The automatic association and the current attachment are different.
   A saved thread state is still discoverable through the association. *)
Inductive gil_mode (T : Type) :=
| NoAssociation
| SavedAssociation (state : T)
| CurrentAssociation (state : T).
Arguments NoAssociation {T}.
Arguments SavedAssociation {T} _.
Arguments CurrentAssociation {T} _.

Inductive prior_lock := AlreadyHeld | NotHeld.

Record auto_context (T : Type) := AutoContext {
  association : gil_mode T;
  prior_modes : list (gil_mode T)
}.
Arguments AutoContext {T} _ _.
Arguments association {T} _.
Arguments prior_modes {T} _.

Section Scopes.
  Context {T : Type}.
  Implicit Types (ctx : auto_context T) (t : T).

  Definition associated_thread ctx :=
    match association ctx with
    | NoAssociation => None
    | SavedAssociation t | CurrentAssociation t => Some t
    end.

  Definition lock_on_entry ctx :=
    match association ctx with CurrentAssociation _ => AlreadyHeld | _ => NotHeld end.

  Definition entered_scope ctx t :=
    AutoContext (CurrentAssociation t) (association ctx :: prior_modes ctx).

  Fixpoint valid_scopes t (modes : list (gil_mode T)) :=
    match modes with
    | [] => True
    | NoAssociation :: older => older = []
    | SavedAssociation u :: older | CurrentAssociation u :: older =>
        t = u /\ valid_scopes t older
    end.

  Definition consistent_scopes ctx :=
    match associated_thread ctx with
    | None => prior_modes ctx = []
    | Some t => valid_scopes t (prior_modes ctx)
    end.

  Lemma entered_valid ctx t :
    consistent_scopes (entered_scope ctx t) <->
      consistent_scopes ctx /\ (forall u, associated_thread ctx = Some u -> t = u).
  Proof. destruct ctx as [[|u|u] older]; rewrite /consistent_scopes /associated_thread /=; naive_solver. Qed.

  Lemma automatic_outermost ctx t :
    consistent_scopes (entered_scope ctx t) -> association ctx = NoAssociation ->
    prior_modes ctx = [].
  Proof. destruct ctx as [[|u|u] older]; rewrite /consistent_scopes /associated_thread /=; naive_solver. Qed.
End Scopes.

(* The profile covers one designated interpreter. The binding justifies
   automatic TLS, safe entry, waiting, allocation and callback effects.
   The ordinary world omits this worker's nesting depth, tracked by ctx. *)
Record gil_model (W Native T I D : Type) `{Countable Native, Countable T, Countable D} :=
  GILModel {
    gil_domain : I -> D;
    automatic_interpreter : I;
    gil_schedule : W -> schedule Native T I D;
    gil_status : W -> run_status;
    supports_auto : worker_id Native -> W -> Prop;
    create_auto : worker_id Native -> T -> W -> W -> Prop;
    wait_auto : worker_id Native -> T -> W -> W -> Prop;
    clear_auto : worker_id Native -> T -> W -> W -> Prop
  }.
Arguments gil_model _ _ _ _ _ {_ _ _ _ _ _}.
Arguments GILModel {W Native T I D _ _ _ _ _ _} _ _ _ _ _ _ _ _.
Arguments gil_domain {W Native T I D _ _ _ _ _ _} _.
Arguments automatic_interpreter {W Native T I D _ _ _ _ _ _} _.
Arguments gil_schedule {W Native T I D _ _ _ _ _ _} _.
Arguments gil_status {W Native T I D _ _ _ _ _ _} _.
Arguments supports_auto {W Native T I D _ _ _ _ _ _} _.
Arguments create_auto {W Native T I D _ _ _ _ _ _} _.
Arguments wait_auto {W Native T I D _ _ _ _ _ _} _.
Arguments clear_auto {W Native T I D _ _ _ _ _ _} _.

Section Operations.
  Context {W I : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : gil_model W Native T I D.
  Variable worker : worker_id Native.
  Local Notation domain := (gil_domain model).
  Local Notation main := (automatic_interpreter model).
  Local Notation project := (gil_schedule model).
  Implicit Types (ctx : auto_context T) (t : T) (w after : W).

  Definition gil_ready w :=
    outside_finalization (gil_status model w) /\ supports_auto model worker w /\
      coherent_schedule domain (project w).

  Definition auto_valid ctx w :=
    gil_ready w /\ consistent_scopes ctx /\
    match association ctx with
    | NoAssociation => detached_worker (project w) worker
    | SavedAssociation t => detached_worker (project w) worker /\ registered (project w) t worker main
    | CurrentAssociation t => running_state domain (project w) worker t main
    end.

  Definition wait_and_attach t w after :=
    exists ready, wait_auto model worker t w ready /\ gil_ready ready /\
      acquire_thread domain (gil_status model ready) worker t main (project ready) (project after).

  Definition automatic_entry ctx w t after :=
    match association ctx with
    | CurrentAssociation u => t = u /\ after = w
    | SavedAssociation u => t = u /\ wait_and_attach t w after
    | NoAssociation =>
        exists created, thread_homes (project w) !! t = None /\
          create_auto model worker t w created /\ gil_ready created /\
          project created = bind_thread (project w) t worker main /\
          wait_and_attach t created after
    end.

  Definition ensure_step ctx w t after :=
    auto_valid ctx w /\ automatic_entry ctx w t after /\ auto_valid (entered_scope ctx t) after.

  (* The outer automatic frame remains live while clearing fields.
     Destructors may enter and release nested scopes on this same state.
     Only after clearing returns is it detached and retired. *)
  Definition automatic_exit ctx t w after :=
    match association ctx with
    | CurrentAssociation u => t = u /\ after = w
    | SavedAssociation u => t = u /\ release_thread domain worker t main (project w) (project after)
    | NoAssociation =>
        exists cleared detached, clear_auto model worker t w cleared /\
          auto_valid (entered_scope ctx t) cleared /\
          release_thread domain worker t main (project cleared) detached /\
          project after = retire_thread detached t
    end.

  Definition release_step ctx t w after :=
    auto_valid (entered_scope ctx t) w /\ automatic_exit ctx t w after /\ auto_valid ctx after.

  Definition balanced_scope ctx w after :=
    exists t during, ensure_step ctx w t during /\ release_step ctx t during after.

  Lemma ensured_current ctx w t after :
    ensure_step ctx w t after ->
    current_thread (project after) worker = Some (Some t) /\
      state_interpreter (project after) t = Some main.
  Proof.
    intros (_ & _ & _ & _ & Hcurrent & Hhome & _).
    split; [by apply current_attached|apply interpreter_registered; by exists worker].
  Qed.

  Lemma saved_still_associated ctx t w :
    auto_valid ctx w -> association ctx = SavedAssociation t ->
    associated_thread ctx = Some t /\ current_thread (project w) worker = Some None /\
      state_interpreter (project w) t = Some main.
  Proof.
    intros (_ & _ & Hentry) Hsaved. rewrite Hsaved in Hentry.
    rewrite /associated_thread Hsaved. split; first done. split.
    - apply current_detached. exact (proj1 Hentry).
    - apply interpreter_registered. exists worker. exact (proj2 Hentry).
  Qed.

  Lemma ensure_nested ctx t w u after :
    ensure_step (entered_scope ctx t) w u after -> u = t /\ after = w.
  Proof. by intros (_ & Hsame & _). Qed.

  Lemma release_nested ctx t w u after :
    release_step (entered_scope ctx t) u w after -> u = t /\ after = w.
  Proof. by intros (_ & Hsame & _). Qed.

  Lemma balanced_nested ctx t w after :
    balanced_scope (entered_scope ctx t) w after -> after = w.
  Proof.
    intros (u & during & Hfirst & Hsecond).
    destruct (ensure_nested _ _ _ _ _ Hfirst) as [-> ->].
    exact (proj2 (release_nested _ _ _ _ _ Hsecond)).
  Qed.

  Lemma automatic_retired ctx t w after :
    association ctx = NoAssociation -> release_step ctx t w after ->
    thread_homes (project after) !! t = Some None /\
      current_thread (project after) worker = Some None.
  Proof.
    intros Hnone (_ & Hexit & _ & _ & Hdetached).
    rewrite /automatic_exit Hnone in Hexit. rewrite Hnone in Hdetached.
    destruct Hexit as (cleared & detached & _ & _ & _ & Heq). split.
    - by rewrite Heq /retire_thread /record_thread /= lookup_insert_eq.
    - by apply current_detached.
  Qed.

  Lemma reentrant_pair ctx t w :
    auto_valid (entered_scope ctx t) w ->
    ensure_step (entered_scope ctx t) w t w /\ release_step (entered_scope ctx t) t w w.
  Proof.
    intros Houter.
    have Hinner : auto_valid (entered_scope (entered_scope ctx t) t) w.
    { destruct Houter as (Hready & Hconsistent & Hrunning).
      split; first done. split; last done.
      apply entered_valid. split; first done. intros u [= ->]. done. }
    by split.
  Qed.

  Lemma cleanup_reentry ctx t w after :
    association ctx = NoAssociation -> release_step ctx t w after ->
    exists cleared, clear_auto model worker t w cleared /\
      balanced_scope (entered_scope ctx t) cleared cleared.
  Proof.
    intros Hnone (_ & Hexit & _). rewrite /automatic_exit Hnone in Hexit.
    destruct Hexit as (cleared & detached & Hclear & Houter & _).
    exists cleared. split; first done. exists t, cleared. by apply reentrant_pair.
  Qed.
End Operations.
