From Stdlib Require Import List Bool ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Indexed Codecs Lookup
  Calls VectorArguments VectorCall.
Import ListNotations.

Inductive tracing := Suppress | Resume.

(* A concrete instantiation of the interpreter-hook call uses the
   ordinary vectorcall protocol with exactly two positional arguments. *)
Definition vector_hook {W K S E : Type} `{Countable Id} (m : vector_model W Id K S E)
    hook name args := direct m hook (VectorArgs [name; args] []).

Lemma hook_callable {W K S E : Type} `{Countable Id} (m : vector_model W Id K S E)
    hook name args w result after :
  vector_hook m hook name args w (Returned result) after ->
  dispatch (calls m) w hook <> NotCallable.
Proof. intros [_ Hcall]. done. Qed.

Record audit_model (W O C E : Type) := {
  attached : W -> bool;
  tuple_ops : array_model W O E;
  empty_tuple : effect W O E;
  bad_arguments : option E -> W -> E -> W -> Prop;
  global_hooks : W -> list C;
  native_call : C -> text -> O -> effect W unit E;
  tracing_enabled : W -> bool;
  probe : text -> O -> W -> W -> Prop;
  python_hooks : W -> option O;
  codec_ops : codec_model W O E;
  iterator : O -> effect W O E;
  advance : O -> effect W (option O) E;
  trace_key : O;
  lookup : lookup_model W O E;
  truth : O -> effect W bool E;
  trace : tracing -> option E -> W -> W -> Prop;
  python_call : O -> O -> O -> effect W O E;
  release : O -> option E -> W -> W -> Prop;
  release_saved : E -> E -> W -> W -> Prop
}.
Arguments attached {W O C E} _.
Arguments tuple_ops {W O C E} _.
Arguments empty_tuple {W O C E} _.
Arguments bad_arguments {W O C E} _.
Arguments global_hooks {W O C E} _.
Arguments native_call {W O C E} _.
Arguments tracing_enabled {W O C E} _.
Arguments probe {W O C E} _.
Arguments python_hooks {W O C E} _.
Arguments codec_ops {W O C E} _.
Arguments iterator {W O C E} _.
Arguments advance {W O C E} _.
Arguments trace_key {W O C E} _.
Arguments lookup {W O C E} _.
Arguments truth {W O C E} _.
Arguments trace {W O C E} _.
Arguments python_call {W O C E} _.
Arguments release {W O C E} _.
Arguments release_saved {W O C E} _.

Definition indicator {E} saved (out : api_result unit E) :=
  match out with Returned _ => saved | Raised e => Some e end.

Section Audit.
  Context {W O C E : Type}.
  Variable m : audit_model W O C E.
  Local Notation drop := (release m).
  Local Notation status := (api_result unit E).

  Definition enabled w :=
    attached m w && match global_hooks m w, python_hooks m w with
      | [], None => tracing_enabled m w
      | _, _ => true
      end.

  (* Global hooks are append-only during normal operation. Read the
     next link after calling the current hook since that call can add
     a hook. A failing native hook must have established an exception. *)
  Inductive native event args : nat -> effect W unit E :=
  | NativeDone i w : nth_error (global_hooks m w) i = None ->
      native event args i w (Returned tt) w
  | NativeFail i hook w e after :
      nth_error (global_hooks m w) i = Some hook ->
      native_call m hook event args w (Raised e) after ->
      native event args i w (Raised e) after
  | NativeNext i hook w mid out after :
      nth_error (global_hooks m w) i = Some hook ->
      native_call m hook event args w (Returned tt) mid ->
      native event args (S i) mid out after ->
      native event args i w out after.

  Definition can_trace hook :=
    chain (optional_lookup (lookup m) Attribute hook (trace_key m)) (fun hit =>
      match hit with
      | None => succeed false
      | Some x => cleanup drop x (truth m x)
      end).

  Definition invoke hook name args (can : bool) : effect W O E :=
    if can then fun w out after => exists before mid,
      trace m Resume None w before /\ python_call m hook name args before out mid /\
      trace m Suppress (pending out) mid after
    else python_call m hook name args.

  Definition one_hook hook name args :=
    chain (can_trace hook) (fun can =>
      chain (invoke hook name args can) (fun x => cleanup drop x (succeed tt))).

  (* An iterator can observe hooks appended during the event. A failed
     hook stays alive until tracing has been restored. *)
  Inductive python name args it : W -> status -> option O -> W -> Prop :=
  | Exhausted w after : advance m it w (Returned None) after ->
      python name args it w (Returned tt) None after
  | NextFailed w e after : advance m it w (Raised e) after ->
      python name args it w (Raised e) None after
  | HookFailed w hook ready e after :
      advance m it w (Returned (Some hook)) ready ->
      one_hook hook name args ready (Raised e) after ->
      python name args it w (Raised e) (Some hook) after
  | Continue w hook ready done mid out held after :
      advance m it w (Returned (Some hook)) ready ->
      one_hook hook name args ready (Returned tt) done ->
      drop hook None done mid -> python name args it mid out held after ->
      python name args it w out held after.

  Definition traced name args it : effect W unit E := fun w out after =>
    exists start held done resumed, trace m Suppress None w start /\
      python name args it start out held done /\
      trace m Resume (pending out) done resumed /\
      match held with
      | None => after = resumed
      | Some hook => drop hook (pending out) resumed after
      end.

  Definition interpreted event args : effect W unit E := fun w =>
    match python_hooks m w with
    | None => succeed tt w
    | Some hooks =>
        chain (decode_call (codec_ops m) UTF8 None event) (fun name =>
          cleanup drop name (chain (iterator m hooks)
            (fun it => cleanup drop it (traced name args it)))) w
    end.

  Definition notify (tracing : bool) event args :=
    chain (native event args 0) (fun _ w out after =>
      if tracing then exists mid, probe m event args w mid /\ interpreted event args mid out after
      else interpreted event args w out after).

  (* [prepare] produces a temporary strong tuple, possibly through a
     format-specific argument builder. It runs only when auditing is
     enabled and the old raised exception has been detached. *)
  Definition audit event (prepare : effect W O E) saved : effect W unit E :=
    fun w out after =>
      if enabled w then exists mid,
        chain prepare (fun args =>
          cleanup drop args (notify (tracing_enabled m w) event args)) w out mid /\
        match out, saved with
        | Raised e, Some old => release_saved m old e mid after
        | _, _ => after = mid
        end
      else succeed tt w out after.

  Definition empty_args : effect W O E := fun w out after =>
    empty_tuple m w out after /\
    match out with
    | Returned args => contents (tuple_ops m) TuplePayload after args = Some []
    | Raised _ => True
    end.

  Definition empty event := audit event empty_args.

  (* PySys_AuditTuple checks the type before even the no-hook fast path.
     An existing tuple, including a subclass, is passed unchanged. *)
  Definition tuple event (args : option O) saved : effect W unit E := fun w =>
    match args with
    | None => empty event saved w
    | Some obj =>
        match contents (tuple_ops m) TuplePayload w obj with
        | Some _ => audit event (succeed obj) saved w
        | None => reject (bad_arguments m saved) w
        end
    end.

  Definition admissible w (args : option O) :=
    match args with None => True | Some _ => attached m w = true end.

  Lemma empty_tuple_equiv event saved : tuple event None saved = empty event saved.
  Proof. reflexivity. Qed.

  Lemma idle event prepare saved w out after :
    enabled w = false -> audit event prepare saved w out after ->
    out = Returned tt /\ after = w /\ indicator saved out = saved.
  Proof.
    intros H. unfold audit. rewrite H. intros [-> ->]. done.
  Qed.

  Lemma invalid event obj saved w out after :
    contents (tuple_ops m) TuplePayload w obj = None ->
    tuple event (Some obj) saved w out after ->
    exists e, out = Raised e /\ bad_arguments m saved w e after.
  Proof. intros H. unfold tuple. by rewrite H. Qed.

  Lemma first_failure event args hook tail w out after :
    global_hooks m w = hook :: tail ->
    (forall mid, ~ native_call m hook event args w (Returned tt) mid) ->
    native event args 0 w out after ->
    exists e, out = Raised e /\ native_call m hook event args w (Raised e) after.
  Proof.
    intros Hhooks Hfailed H. inversion H; subst;
      match goal with H : nth_error _ _ = _ |- _ => rewrite Hhooks /= in H end.
    - discriminate.
    - exists e. intuition congruence.
    - exfalso. apply (Hfailed mid). congruence.
  Qed.

  Lemma replaced event prepare old w e after :
    audit event prepare (Some old) w (Raised e) after ->
    exists mid, release_saved m old e mid after.
  Proof.
    unfold audit. destruct (enabled w); [intros (mid & _ & H); by exists mid|].
    intros [H _]. discriminate.
  Qed.
End Audit.


Section ObjectFormat.
  Context {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable pack : list O -> effect W O E.
  Variable null_item : W -> E -> W -> Prop.

  Definition packed (xs : list O) : effect W O E := fun w out after =>
    pack xs w out after /\ match out with
    | Returned tuple => contents (tuple_ops m) TuplePayload after tuple = Some xs
    | Raised _ => True
    end.

  (* A single O in Py_VaBuildValue acquires a new reference to the
     supplied object. The auditing adapter packs just the non-tuples
     and then releases the temporary object on either exit. *)
  Definition wrap obj : effect W O E := fun w =>
    match contents (tuple_ops m) TuplePayload w obj with
    | Some _ => succeed obj w
    | None => cleanup (release m) obj (packed [obj]) w
    end.

  Definition object_args (item : option O) : effect W O E := fun w =>
    match item with
    | None => reject null_item w
    | Some obj => wrap obj w
    end.

  Definition single event item := audit m event (object_args item).

  Lemma tuple_format_equiv event x xs saved w out after :
    contents (tuple_ops m) TuplePayload w x = Some xs ->
    single event (Some x) saved w out after <-> tuple m event (Some x) saved w out after.
  Proof.
    intros Htuple. unfold single, tuple, audit. rewrite Htuple.
    destruct (enabled m w); last done. unfold chain, object_args, wrap. by rewrite Htuple.
  Qed.

  Lemma null_ignored event saved w out after :
    enabled m w = false -> single event None saved w out after ->
    out = Returned tt /\ after = w.
  Proof. intros H. unfold single, audit. by rewrite H. Qed.
End ObjectFormat.
