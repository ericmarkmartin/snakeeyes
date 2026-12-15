From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import Exception Errors State.
Import ListNotations.

(* A handler slot may be empty even when an enclosing exception is being
   handled. The pending exception is a separate option E in the runtime
   contracts. There is always a current slot, including at top level. *)
Record handler_stack (E : Type) := Handlers {
  local_handler : option E;
  enclosing : list (option E)
}.
Arguments Handlers {E} _ _.
Arguments local_handler {E} _.
Arguments enclosing {E} _.

Section Operations.
  Context {E : Type}.
  Implicit Types (s : handler_stack E) (next : option E).

  Definition handler_slots s := local_handler s :: enclosing s.
  Definition push_frame next s := Handlers next (handler_slots s).
  Definition write_frame next s := Handlers next (enclosing s).

  Fixpoint first_handler (slots : list (option E)) : option E :=
    match slots with
    | [] => None
    | Some e :: _ => Some e
    | None :: tail => first_handler tail
    end.

  Definition visible_handler s := first_handler (handler_slots s).

  Lemma visible_member s e :
    visible_handler s = Some e -> In (Some e) (handler_slots s).
  Proof.
    unfold visible_handler. induction (handler_slots s) as [|[x|] tail IH].
    - discriminate.
    - simpl. auto.
    - simpl. auto.
  Qed.

  Lemma visible_write s e :
    visible_handler (write_frame (Some e) s) = Some e.
  Proof. reflexivity. Qed.

  Lemma visible_inherited s :
    visible_handler (push_frame None s) = visible_handler s.
  Proof. reflexivity. Qed.

  Lemma clear_uncovers next s :
    visible_handler (write_frame None (push_frame next s)) = visible_handler s.
  Proof. reflexivity. Qed.

  (* Replacing a slot releases exactly its previous contents. In
     particular writing into an empty slot does not release the visible
     exception from an enclosing scope. *)
  Lemma empty_inherits s e :
    visible_handler s = Some e ->
    local_handler (push_frame None s) = None /\
    visible_handler (push_frame None s) = Some e.
  Proof. auto. Qed.
End Operations.

Section StateBridge.
  Context {W O E : Type}.
  Variable model : state_model W O E.
  Variable frames : W -> handler_stack E.

  (* Relate just the observations and the frame edit. Releasing the old
     instance happens afterwards and may change the world again. *)
  Record reflects_handlers : Prop := {
    read_frames : forall w,
      handled (exceptions (errors model)) w = visible_handler (frames w);
    edit_frames : forall next w old mid, put_handler model next w old mid ->
      old = local_handler (frames w) /\ frames mid = write_frame next (frames w)
  }.

  Lemma change_local (laws : reflects_handlers) next w err after :
    change_handler model next w err after <->
    exists mid,
      put_handler model next w (local_handler (frames w)) mid /\
      clear_effect (release_handled model err) (local_handler (frames w)) mid after.
  Proof.
    split.
    - intros (old & mid & Hedit & _ & Hrelease).
      destruct (edit_frames laws _ _ _ _ Hedit) as [-> _]. now exists mid.
    - intros (mid & Hedit & Hrelease). exists (local_handler (frames w)), mid.
      split; [assumption|]. split; [|assumption]. intros e ->.
      destruct (edit_frames laws _ _ _ _ Hedit) as [_ Hframes].
      rewrite (read_frames laws), Hframes. apply visible_write.
  Qed.

  Lemma clear_local (laws : reflects_handlers) w err after s next :
    frames w = push_frame next s ->
    change_handler model None w err after ->
    exists mid, handled (exceptions (errors model)) mid = visible_handler s /\
      clear_effect (release_handled model err) next mid after.
  Proof.
    intros Hs Hchange. apply (change_local laws) in Hchange as (mid & Hedit & Hrelease).
    destruct (edit_frames laws _ _ _ _ Hedit) as [_ Hmid].
    exists mid. split.
    - rewrite (read_frames laws), Hmid, Hs. apply clear_uncovers.
    - rewrite Hs in Hrelease. exact Hrelease.
  Qed.
End StateBridge.
