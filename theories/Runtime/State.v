From SnakeEyes.Runtime Require Import Result Exception Errors.

(* A missing field is a NULL pointer. Some (none_object view) is a
   reference to Python None and must be accounted for like any other. *)
Record triple (O : Type) := Triple {
  exc_type : option O;
  exc_value : option O;
  exc_trace : option O
}.
Arguments Triple {O} _ _ _.
Arguments exc_type {O} _.
Arguments exc_value {O} _.
Arguments exc_trace {O} _.

Definition empty_triple {O} : triple O := Triple None None None.

Section Snapshot.
  Context {W O E : Type}.
  Variable view : exception_view W O E.
  Variable w : W.

  (* Profile for runtimes with a normalized pending error, as in 3.13. *)
  Definition pending_parts (err : option E) :=
    match err with
    | None => empty_triple
    | Some e => Triple (Some (class_of view w e)) (Some (instance view e)) (traceback view w e)
    end.

  Definition handled_parts :=
    let none := Some (none_object view) in
    match handled view w with
    | None => Triple none None none
    | Some e => Triple (Some (class_of view w e)) (Some (instance view e))
        (match traceback view w e with None => none | tb => tb end)
    end.

  Inductive handler_input : option O -> option E -> Prop :=
  | ClearHandler : handler_input None None
  | ClearHandlerNone : handler_input (Some (none_object view)) None
  | SetHandler e : instance_of view w (instance view e) = Some e ->
      handler_input (Some (instance view e)) (Some e).
End Snapshot.

Record state_model (W O E : Type) := {
  errors : error_model W O E;
  (* The previous value of this frame can differ from the topmost
     nonempty entry. Clearing a frame can uncover an outer handler. *)
  put_handler : option E -> W -> option E -> W -> Prop;
  release_handled : option E -> E -> W -> W -> Prop;
  release_legacy : option E -> O -> W -> W -> Prop;
  release_pending : option E -> E -> W -> W -> Prop;
  (* Account for consuming the old inputs and retrying with a new error,
     including a possible recursion-limit error. *)
  prepare_retry : triple O -> E -> W -> E -> W -> Prop
}.
Arguments errors {W O E} _.
Arguments put_handler {W O E} _.
Arguments release_handled {W O E} _.
Arguments release_legacy {W O E} _.
Arguments release_pending {W O E} _.
Arguments prepare_retry {W O E} _.

Section State.
  Context {W O E : Type}.
  Variable model : state_model W O E.
  Let view := exceptions (errors model).

  Definition change_handler next w err after :=
    exists old mid, put_handler model next w old mid /\
      (forall e, next = Some e -> handled view mid = Some e) /\
      clear_effect (release_handled model err) old mid after.

  (* SetExcInfo takes the active exception from value alone. It still
     consumes all three arguments, in value, type, traceback order. *)
  Definition set_info (parts : triple O) next w err after :=
    exists a b c, change_handler next w err a /\
      clear_effect (release_legacy model err) (exc_value parts) a b /\
      clear_effect (release_legacy model err) (exc_type parts) b c /\
      clear_effect (release_legacy model err) (exc_trace parts) c after.

  Definition retry_parts (old : triple O) e w :=
    Triple (Some (class_of view w e)) (Some (instance view e))
      (match traceback view w e with None => exc_trace old | tb => tb end).

  (* Successful normalization leaves the separate traceback slot alone.
     It does not install that traceback on the exception. If a constructor
     fails, normalization can restart with the error raised by that call. *)
  Inductive normalize_parts : triple O -> W -> triple O -> W -> Prop :=
  | NoException w : normalize_parts empty_triple w empty_triple w
  | Normalized cls value tb w e after actual :
      normalize (errors model) cls value w (Returned e) after ->
      (actual = cls \/ (value = Some (instance view e) /\ actual = class_of view w e)) ->
      normalize_parts (Triple (Some cls) value tb) w
        (Triple (Some actual) (Some (instance view e)) tb) after
  | Retry cls value tb w e mid next start result after :
      normalize (errors model) cls value w (Raised e) mid ->
      prepare_retry model (Triple (Some cls) value tb) e mid next start ->
      normalize_parts (retry_parts (Triple (Some cls) value tb) next start) start result after ->
      normalize_parts (Triple (Some cls) value tb) w result after.

  Definition valid_input w (parts : triple O) :=
    match exc_type parts with
    | None => parts = empty_triple
    | Some cls => class_valid view w cls
    end.

  Lemma normalize_empty w result after :
    normalize_parts empty_triple w result after -> result = empty_triple /\ after = w.
  Proof. intros H; inversion H; auto. Qed.

  Lemma normalize_has_instance cls value tb w result after :
    normalize_parts (Triple (Some cls) value tb) w result after ->
    exists actual e, exc_type result = Some actual /\ exc_value result = Some (instance view e).
  Proof.
    intros H. remember (Triple (Some cls) value tb) as input eqn:Heq.
    revert cls value tb Heq. induction H; intros cls' value' tb' Heq; try discriminate.
    - simpl. eauto.
    - eapply IHnormalize_parts. reflexivity.
  Qed.
End State.
