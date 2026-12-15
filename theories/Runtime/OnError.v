From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import Result Effects.

(* A temporary becomes part of the result on success. Release it only
   when the remaining work fails, preserving the pending exception. *)
Definition on_error {W A O E} (release : O -> option E -> W -> W -> Prop)
    (obj : O) (action : effect W A E) : effect W A E :=
  fun w out after =>
    match out with
    | Returned _ => action w out after
    | Raised e => exists mid, action w out mid /\ release obj (Some e) mid after
    end.

Section Rules.
  Context {W A O E : Type}.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable action : effect W A E.

  Lemma keep_success x w v after :
    on_error release x action w (Returned v) after <-> action w (Returned v) after.
  Proof. split; intros H; exact H. Qed.

  Lemma release_failure x w e after :
    on_error release x action w (Raised e) after <->
    cleanup release x action w (Raised e) after.
  Proof. split; intros H; exact H. Qed.
End Rules.

(* References are released from left to right. A finalizer can change
   what the next release will observe. Repetitions count separately. *)
Fixpoint release_all {W O E : Type} (release : O -> option E -> W -> W -> Prop)
    (objects : list O) (err : option E) (w after : W) : Prop :=
  match objects with
  | nil => after = w
  | cons x rest => exists mid, release x err w mid /\ release_all release rest err mid after
  end.

Lemma release_append {W O E : Type} (release : O -> option E -> W -> W -> Prop)
    xs ys err w after :
  release_all release (xs ++ ys) err w after <->
  exists mid, release_all release xs err w mid /\ release_all release ys err mid after.
Proof.
  revert w. induction xs as [|x tail IH]; simpl; intros w.
  - split; [eauto|intros [? [-> H]]; assumption].
  - split.
    + intros [m [H Hrest]]. apply IH in Hrest. firstorder.
    + intros [m [[k [Hx Htail]] Hys]]. exists k. split; [exact Hx|apply IH; eauto].
Qed.
