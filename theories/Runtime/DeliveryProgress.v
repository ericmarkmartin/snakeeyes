From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import ExceptionDelivery.

Section Progress.
  Context {W E Task : Type}.
  Variable d : delivery W E Task.
  Implicit Types (P Q : W -> Prop).

  Lemma delivery_progress q w P :
    delivery_safe d q w P ->
    (∃ next u, deliver d q w next u) ∧
    ∀ next u, deliver d q w next u ->
      match next with
      | Some r => delivery_safe d r u P
      | None => P u
      end.
  Proof.
    intros (I & H & Hstep). destruct (Hstep _ _ H) as [Hmove Hnext].
    split; first done. intros [r|] u Hrun; last exact (Hnext _ _ Hrun).
    exists I. split; last done. exact (Hnext _ _ Hrun).
  Qed.

  (* Strengthening the postcondition needs evidence only for
     completing paths. Infinite paths keep their progress proof. *)
  Lemma delivery_strengthen q w P Q :
    delivery_safe d q w P ->
    (∀ t, delivery_path d q w t -> P t -> Q t) ->
    delivery_safe d q w Q.
  Proof.
    intros (I & H & Hstep) Hpost.
    exists (λ a v, I a v ∧ ∀ t, delivery_path d a v t -> P t -> Q t).
    split; first done. intros a v [Ha Hall].
    destruct (Hstep _ _ Ha) as [Hmove Hnext].
    split; first done. intros [b|] u Hrun.
    - split; first exact (Hnext _ _ Hrun).
      intros t Hpath. apply Hall. exact (DeliveryMore d _ _ _ _ _ Hrun Hpath).
    - apply Hall; first by apply DeliveryDone. exact (Hnext _ _ Hrun).
  Qed.
End Progress.
