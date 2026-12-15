From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Modules ModuleDef MethodDef ModuleFunctions.
Import ListNotations.
Local Open Scope Z_scope.

Inductive support := MainOnly | SharedGIL | PerInterpreterGIL.
Inductive slot (Fn : Type) :=
  | Create (fn : Fn)
  | Execute (fn : Fn)
  | Interpreters (mode : support)
  | UsesGIL (uses : bool)
  | Unknown (tag : Z).
Arguments Create {Fn} _.
Arguments Execute {Fn} _.
Arguments Interpreters {Fn} _.
Arguments UsesGIL {Fn} _.
Arguments Unknown {Fn} _.

Definition tag {Fn} (entry : slot Fn) :=
  match entry with
  | Create _ => 1 | Execute _ => 2 | Interpreters _ => 3 | UsesGIL _ => 4
  | Unknown n => n
  end.

Definition valid_slot {Fn} (entry : slot Fn) :=
  match entry with Unknown n => n < 0 \/ 4 < n | _ => True end.

Record description (Fn : Type) := Description {
  name : text;
  doc : option text;
  size : Z;
  methods : option (list (method_def Fn));
  slots : option (list (slot Fn));
  traverse : option Fn;
  clear : option Fn;
  free : option Fn
}.
Arguments Description {Fn} _ _ _ _ _ _ _ _.
Arguments name {Fn} _.
Arguments doc {Fn} _.
Arguments size {Fn} _.
Arguments methods {Fn} _.
Arguments slots {Fn} _.
Arguments traverse {Fn} _.
Arguments clear {Fn} _.
Arguments free {Fn} _.

Definition present {A} (x : option A) := match x with None => false | Some _ => true end.
Definition entries {Fn} (body : description Fn) :=
  match slots body with Some xs => xs | None => [] end.

Definition requires_module {Fn} (body : description Fn) :=
  (0 <? size body) || present (traverse body) || present (clear body) || present (free body).

Inductive invalid_slot :=
  | DuplicateCreate | DuplicateInterpreters | DuplicateGIL | Unrecognized (id : Z).

Record plan (Fn : Type) := Plan {
  creator : option Fn;
  has_exec : bool;
  interpreters : option support;
  gil : option bool
}.
Arguments Plan {Fn} _ _ _ _.
Arguments creator {Fn} _.
Arguments has_exec {Fn} _.
Arguments interpreters {Fn} _.
Arguments gil {Fn} _.

Section Slots.
  Context {Fn : Type}.

  (* Creation first validates the entire slot table. Execution walks it
     again in order and does not perform this duplicate check. *)
  Fixpoint scan (xs : list (slot Fn)) (acc : plan Fn) : api_result (plan Fn) invalid_slot :=
    let mk := creator acc in let run := has_exec acc in
    let mode := interpreters acc in let uses := gil acc in
    match xs with
    | [] => Returned acc
    | Create f :: rest =>
        if present mk then Raised DuplicateCreate
        else scan rest (Plan (Some f) run mode uses)
    | Execute _ :: rest => scan rest (Plan mk true mode uses)
    | Interpreters s :: rest =>
        if present mode then Raised DuplicateInterpreters
        else scan rest (Plan mk run (Some s) uses)
    | UsesGIL b :: rest =>
        if present uses then Raised DuplicateGIL
        else scan rest (Plan mk run mode (Some b))
    | Unknown id :: _ => Raised (Unrecognized id)
    end.

  Definition validate (body : description Fn) :=
    scan (entries body) (Plan None false None None).

  Definition compatibility (p : plan Fn) :=
    match interpreters p with None => SharedGIL | Some mode => mode end.

  Definition needs_check (main own_gil : bool) p :=
    negb main && match compatibility p with
                 | MainOnly => true | SharedGIL => own_gil | PerInterpreterGIL => false
                 end.

  Lemma repeated_exec f g :
    scan [Execute f; Execute g] (Plan None false None None) =
      Returned (Plan None true None None).
  Proof. reflexivity. Qed.

  Lemma duplicate_create (f g : Fn) :
    scan [Create f; Create g] (Plan None false None None) = Raised DuplicateCreate.
  Proof. reflexivity. Qed.
End Slots.

(* A state address and a definition address inhabit the same abstract
   pointer type as the shared module metadata model. *)
Record extensions (W O D Fn E : Type) := {
  numbers : numbering W D;
  body : D -> description Fn;
  slot_consistent : forall d, has_slots numbers d = present (slots (body d));
  method_ops : method_model W O D Fn E;
  allocate_state : O -> Z -> effect W unit E;
  zeroed : W -> D -> Z -> Prop
}.
Arguments numbers {W O D Fn E} _.
Arguments body {W O D Fn E} _.
Arguments slot_consistent {W O D Fn E} _.
Arguments method_ops {W O D Fn E} _.
Arguments allocate_state {W O D Fn E} _.
Arguments zeroed {W O D Fn E} _.

Definition module_ops {W O D Fn E} (m : extensions W O D Fn E) := objects (method_ops m).

Section State.
  Context {W O D Fn E : Type}.
  Variable m : extensions W O D Fn E.
  Let mm := module_ops m.

  (* Even a zero-byte allocation gives a non-null execution marker.
     Existing state is reused without resetting the bytes. *)
  Definition ensure_state x n : effect W unit E :=
    fun w out after =>
    exists old, modules mm w x = Some old /\
      match state old with
      | Some _ => succeed tt w out after
      | None => allocate_state m x n w out after /\
          match out with
          | Raised _ => True
          | Returned _ => exists buffer,
              modules mm after x =
                Some (ModuleData (namespace_dict old) (definition old) (Some buffer)) /\
              zeroed m after buffer n
          end
      end.

  Lemma reused x n w data p out after :
    modules mm w x = Some data -> state data = Some p ->
    ensure_state x n w out after -> out = Returned tt /\ after = w.
  Proof.
    intros Hdata Hstate [old [Hold H]].
    assert (old = data) by congruence. subst old. now rewrite Hstate in H.
  Qed.

  Lemma allocated x n w data after :
    modules mm w x = Some data -> state data = None ->
    ensure_state x n w (Returned tt) after ->
    exists p, modules mm after x =
      Some (ModuleData (namespace_dict data) (definition data) (Some p)) /\
      zeroed m after p n.
  Proof.
    intros Hdata Hstate [old [Hold H]].
    assert (old = data) by congruence. subst old. rewrite Hstate in H. exact (proj2 H).
  Qed.
End State.
