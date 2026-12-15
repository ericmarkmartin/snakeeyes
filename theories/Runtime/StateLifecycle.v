From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result ThreadIdentity Threads ThreadSwitch ThreadAPI.
Require SnakeEyes.Runtime.Audit SnakeEyes.Runtime.Metadata.

(* A low-level allocation has no initialized Python namespace yet.
   The runtime must establish a separate initialization transition. *)
Inductive interpreter_phase := RawInterpreter | ReadyInterpreter | ClearedInterpreter | RetiredInterpreter.

Record lifecycle (W T I O C E : Type) := Lifecycle {
  phase : W -> I -> option interpreter_phase;
  cleared : W -> T -> Prop;
  new_state : I -> W -> option T -> W -> Prop;
  clear_fields : T -> W -> W -> Prop;
  delete_state : T -> W -> W -> Prop;
  audit_hooks : Audit.audit_model W O C E;
  creation_safe : W -> Prop;
  create_raw : W -> I -> W -> Prop;
  teardown_safe : I -> W -> Prop;
  clear_imports : I -> W -> W -> Prop;
  clear_ignored : E -> W -> W -> Prop;
  clear_interpreter_fields : I -> W -> W -> Prop;
  delete_interpreter : I -> W -> W -> Prop
}.
Arguments Lifecycle {W T I O C E} _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments phase {W T I O C E} _.
Arguments cleared {W T I O C E} _.
Arguments new_state {W T I O C E} _.
Arguments clear_fields {W T I O C E} _.
Arguments delete_state {W T I O C E} _.
Arguments audit_hooks {W T I O C E} _.
Arguments creation_safe {W T I O C E} _.
Arguments create_raw {W T I O C E} _.
Arguments teardown_safe {W T I O C E} _.
Arguments clear_imports {W T I O C E} _.
Arguments clear_ignored {W T I O C E} _.
Arguments clear_interpreter_fields {W T I O C E} _.
Arguments delete_interpreter {W T I O C E} _.

Definition create_event := Metadata.ascii "cpython.PyInterpreterState_New".
Definition clear_event := Metadata.ascii "cpython.PyInterpreterState_Clear".

Section Lifecycle.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Local Notation project := (schedule_of model).
  Implicit Types (t current : T) (i j : I) (w after : W).

  Definition active current i w :=
    attached_thread model worker current i w /\ phase ops w i = Some ReadyInterpreter.

  (* A spare is neither current nor executing on any other worker. *)
  Definition spare current i t w :=
    active current i w /\ usable_thread model worker t i w /\
    unattached (project w) t /\ ~cleared ops w t.

  Definition new_thread_step current i w (out : option T) after :=
    new_state ops i w out after /\
    match out with
    | None => active current i after /\ project after = project w
    | Some t => thread_homes (project w) !! t = None /\
        project after = bind_thread (project w) t worker i /\ spare current i t after
    end.

  (* Clearing may execute arbitrary destructors in the current state.
     It consumes the right to resume the spare but keeps its registration. *)
  Definition cleared_spare current i t w :=
    active current i w /\ registered (project w) t worker i /\ unattached (project w) t /\
      cleared ops w t /\ ~usable_state model w t i.

  Definition clear_thread_step current i t w after :=
    clear_fields ops t w after /\ cleared_spare current i t after.

  Definition delete_thread_step current i t w after :=
    delete_state ops t w after /\ project after = retire_thread (project w) t /\ active current i after.

  Definition temporary_step current i w (created : bool) after :=
    if created then exists t allocated reset,
      new_thread_step current i w (Some t) allocated /\
      clear_thread_step current i t allocated reset /\ delete_thread_step current i t reset after
    else new_thread_step current i w None after.

  Lemma spare_not_current current i t w : spare current i t w -> current <> t.
  Proof. intros (((_ & Hcurrent & _) & _) & _ & Hfree & _) ->. exact (Hfree _ Hcurrent). Qed.

  Lemma cleared_cannot_resume current i t w :
    cleared_spare current i t w -> ~usable_thread model worker t i w.
  Proof. intros (_ & _ & _ & _ & Hblocked) (_ & _ & Huse & _). done. Qed.

  Lemma deleted_state current i t w after :
    delete_thread_step current i t w after ->
    thread_homes (project after) !! t = Some None /\ state_interpreter (project after) t = None.
  Proof.
    intros (_ & Heq & _). by rewrite Heq /state_interpreter /retire_thread /record_thread /= lookup_insert_eq.
  Qed.

  Lemma temporary_result current i w created after :
    temporary_step current i w created after -> active current i after /\
    if created then exists t, thread_homes (project w) !! t = None /\
      thread_homes (project after) !! t = Some None
    else project after = project w.
  Proof.
    destruct created; last by intros [_ Hpost].
    intros (t & allocated & reset & (_ & Hfresh & _) & _ & Hdelete).
    split; first exact (proj2 (proj2 Hdelete)).
    exists t. split; first done. exact (proj1 (deleted_state _ _ _ _ _ Hdelete)).
  Qed.

  (* The public constructor exits the process on a failing status.
     The safe profile requires evidence excluding failure and audit veto. *)
  Definition may_create current i w := active current i w /\ creation_safe ops w.

  Definition no_threads j w := forall t, state_interpreter (project w) t <> Some j.

  Definition new_interpreter_step current i w j after :=
    (exists audited, Audit.empty (audit_hooks ops) create_event None w (Returned tt) audited /\
      phase ops audited j = None /\ create_raw ops audited j after) /\
    active current i after /\ phase ops after j = Some RawInterpreter /\ no_threads j after.

  (* A restricted, quiescent target managed from a different interpreter.
     The binding must justify its initialized fields and exclusive teardown. *)
  Definition may_clear current i j w :=
    active current i w /\ i <> j /\ phase ops w j = Some ReadyInterpreter /\
    no_threads j w /\ teardown_safe ops j w.

  Definition cleared_target current i j w :=
    active current i w /\ i <> j /\ phase ops w j = Some ClearedInterpreter /\ no_threads j w.

  Definition clear_audit w after :=
    Audit.empty (audit_hooks ops) clear_event None w (Returned tt) after \/
    exists e failed, Audit.empty (audit_hooks ops) clear_event None w (Raised e) failed /\
      clear_ignored ops e failed after.

  Definition clear_interpreter_step current i j w after :=
    (exists imports audited, clear_imports ops j w imports /\ clear_audit imports audited /\
      clear_interpreter_fields ops j audited after) /\ cleared_target current i j after.

  Definition delete_interpreter_step current i j w after :=
    delete_interpreter ops j w after /\ active current i after /\
      phase ops after j = Some RetiredInterpreter /\ no_threads j after.

  Lemma raw_needs_initialization current i w j after :
    new_interpreter_step current i w j after ->
    (forall t k, ~may_clear t k j after) /\ (forall t k, ~cleared_target t k j after).
  Proof. intros (_ & _ & Hraw & _). split; intros t k (_ & _ & Hphase & _); congruence. Qed.

  Lemma creation_veto current i w :
    (forall audited, ~Audit.empty (audit_hooks ops) create_event None w (Returned tt) audited) ->
    forall j after, ~new_interpreter_step current i w j after.
  Proof. intros Hfail j after [(audited & Hok & _) _]. exact (Hfail _ Hok). Qed.

  Lemma clear_cannot_repeat current i j w after :
    clear_interpreter_step current i j w after -> forall t k, ~may_clear t k j after.
  Proof. intros (_ & _ & _ & Hclear & _) t k (_ & _ & Hphase & _). congruence. Qed.

  Lemma deletion_final current i j w after :
    delete_interpreter_step current i j w after ->
    (forall t k, ~cleared_target t k j after) /\ (forall t, ~active t j after).
  Proof.
    intros (_ & _ & Hretired & _). split; [intros t k (_ & _ & Hphase & _)|intros t [_ Hphase]];
      congruence.
  Qed.
End Lifecycle.
