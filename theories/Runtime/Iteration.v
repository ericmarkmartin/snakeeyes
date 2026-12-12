From SnakeEyes.Runtime Require Import Result Protocol.

Inductive iteration_kind := Synchronous | Asynchronous.
Inductive iter_route (Slot : Type) :=
| IterMethod (slot : Slot)
| SequenceFallback
| NotIterable.

Arguments IterMethod {Slot} _.
Arguments SequenceFallback {Slot}.
Arguments NotIterable {Slot}.

Definition iter_check kind :=
  match kind with Synchronous => CheckIterator | Asynchronous => CheckAsyncIterator end.

Definition iter_dispatch {Slot} kind (method : option Slot) (has : capability -> bool) :=
  match method with
  | Some s => IterMethod s
  | None =>
      match kind with
      | Synchronous => if supports CheckSequence has then SequenceFallback else NotIterable
      | Asynchronous => NotIterable
      end
  end.

Section Iteration.
  Context {World Object Slot Exception : Type}.
  Variable capabilities : World -> Object -> capability -> bool.
  Variable lookup : iteration_kind -> World -> Object -> option Slot.
  (* Includes validation of a method's return and cleanup of invalid results. *)
  Variable invoke : iteration_kind -> iter_route Slot -> Object -> World ->
    api_result Object Exception -> World -> Prop.

  Definition get_iter_call kind o w out after :=
    let route := iter_dispatch kind (lookup kind w o) (capabilities w o) in
    invoke kind route o w out after /\
    match out with
    | Returned iter => route <> NotIterable /\ supports (iter_check kind) (capabilities after iter) = true
    | Raised _ => True
    end.

  (* The slot can signal exhaustion directly or raise StopIteration.
     Clearing the latter also releases the exception. *)
  Variable advance : Object -> World -> api_result (option Object) Exception -> World -> Prop.
  Variable is_stop : Exception -> bool.
  Variable release_stop : Exception -> World -> World -> Prop.

  Inductive next_call (o : Object) (w : World) : option Object -> option Exception -> World -> Prop :=
  | NextReturn item after : advance o w (Returned item) after ->
      next_call o w item None after
  | NextStop e pending after : advance o w (Raised e) pending ->
      is_stop e = true -> release_stop e pending after ->
      next_call o w None None after
  | NextError e after : advance o w (Raised e) after -> is_stop e = false ->
      next_call o w None (Some e) after.

  Lemma next_error o w item e after :
    next_call o w item (Some e) after ->
    item = None /\ is_stop e = false /\ advance o w (Raised e) after.
  Proof. intros H. inversion H. auto. Qed.
End Iteration.
