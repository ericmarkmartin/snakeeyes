From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Effects Errors ExceptionFields.

(* A complete frame exposes its current line and code. The instruction
   offset is independent of the line and is saved into new tracebacks. *)
Record frame_info (O : Type) := Frame {
  code : O;
  line : Z;
  instruction : Z
}.
Arguments Frame {O} _ _ _.
Arguments code {O} _.
Arguments line {O} _.
Arguments instruction {O} _.

Record node (O : Type) := Node {
  frame : O;
  last_instruction : Z;
  next : option O
}.
Arguments Node {O} _ _ _.
Arguments frame {O} _.
Arguments last_instruction {O} _.
Arguments next {O} _.

Record trace_model (W O E : Type) := {
  fields : field_model W O E;
  frame_at : W -> O -> option (frame_info O);
  node_at : W -> O -> option (node O);
  allocate : node O -> effect W O E
}.
Arguments fields {W O E} _.
Arguments frame_at {W O E} _.
Arguments node_at {W O E} _.
Arguments allocate {W O E} _.

(* PyTraceBack_Here leaves an exception pending on both exits. *)
Definition raised {E} (original : E) (out : api_result unit E) :=
  match out with Returned _ => original | Raised e => e end.

Section Traceback.
  Context {W O E : Type}.
  Variable model : trace_model W O E.
  Let fm := fields model.
  Let ev := view fm.

  Definition head (f : O) (info : frame_info O) original w :=
    Node f (instruction info) (traceback ev w original).

  Definition prepended f info original w after :=
    exists tb, traceback ev after original = Some tb /\
      traceback ev w original <> Some tb /\ is_trace fm after tb /\
      node_at model after tb = Some (head f info original w).

  (* The original exception is temporarily detached. A new node keeps
     the previous traceback alive through replacement of the field.
     Failure installs the original as the new error's context. *)
  Inductive here f info original w : api_result unit E -> W -> Prop :=
  | Attached tb ready updated after :
      frame_at model w f = Some info ->
      allocate model (head f info original w) w (Returned tb) ready ->
      node_at model ready tb = Some (head f info original w) ->
      set_trace fm original ready (Some tb) (Returned tt) updated ->
      release_field fm None tb updated after ->
      traceback ev after original = Some tb ->
      traceback ev w original <> Some tb ->
      is_trace fm after tb ->
      node_at model after tb = Some (head f info original w) ->
      here f info original w (Returned tt) after
  | Chained e ready after :
      frame_at model w f = Some info ->
      allocate model (head f info original w) w (Raised e) ready ->
      replace fm (Link ContextLink) e (Some (instance ev original)) ready None after ->
      here f info original w (Raised e) after.

  Lemma attached_head f info original w after :
    here f info original w (Returned tt) after -> prepended f info original w after.
  Proof. intros H. inversion H; subst. exists tb. auto. Qed.

  (* Releasing a previous context can trigger a finalizer. The link is
     guaranteed at commit, before the previous context is dropped. *)
  Lemma chained_context f info original w e after :
    here f info original w (Raised e) after ->
    exists ready committed,
      allocate model (head f info original w) w (Raised e) ready /\
      linked fm ContextLink committed e = Some (instance ev original) /\
      Exception.clear_effect (release_field fm None) (linked fm ContextLink ready e) committed after.
  Proof.
    intros H. inversion H as [|ex ready final Hframe Hmake Hreplace]; subst.
    destruct Hreplace as [committed [[_ [Hcontext _]] Hdrop]].
    exists ready, committed. auto.
  Qed.

  Definition outcome f info original w (out : api_result unit E) after :=
    match out with
    | Returned _ => prepended f info original w after
    | Raised e => exists committed,
        linked fm ContextLink committed e = Some (instance ev original)
    end.

  Lemma here_outcome f info original w out after :
    here f info original w out after -> outcome f info original w out after.
  Proof.
    unfold outcome. destruct out as [[]|e]; [apply attached_head|].
    intros H. destruct (chained_context _ _ _ _ _ _ H) as [ready [committed [_ [Hlink _]]]].
    eauto.
  Qed.
End Traceback.
