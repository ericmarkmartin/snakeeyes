From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Protocol Iteration
  IteratorDispatch ConsumeIterator.

(* Exact reductions preserve all intermediate worlds, including effects
   from dropping the iterator before a failed item. *)
Section Trace.
  Context {W O E : Type}.
  Variable m : consume_protocol W O E.
  Local Notation get := (open_stream m).
  Local Notation advance := (next_item m).
  Local Notation put := (accept_item m).
  Local Notation drop := (release_item m).
  Implicit Types (x it src key : O) (w mid after : W) (e : E).

  Lemma end_at x it w mid after :
    effect_at (advance it) w (Returned None) mid ->
    (forall last, drop it None mid last <-> last = after) ->
    effect_at (drain m x it) w (Returned tt) after.
  Proof.
    intros Hread Hdrop out last.
    have Hstep : effect_at (consume_step m x it tt) w (Returned (inr tt)) after.
    { intros r end'. split.
      - intros H. inversion H; subst;
          match goal with Hnext : advance _ _ _ _ |- _ =>
            apply Hread in Hnext as [He ->]; try discriminate end.
        split; first done. by apply Hdrop.
      - intros [-> ->]. eapply Done; [by apply Hread|by apply Hdrop]. }
    exact (iterate_at _ _ _ _ _ Hstep _ _).
  Qed.

  Lemma read_error_at x it w e mid after :
    effect_at (advance it) w (Raised e) mid ->
    (forall last, drop it (Some e) mid last <-> last = after) ->
    effect_at (drain m x it) w (Raised e) after.
  Proof.
    intros Hread Hdrop out last.
    have Hstep : effect_at (consume_step m x it tt) w (Raised e) after.
    { intros r end'. split.
      - intros H. inversion H; subst;
          match goal with Hnext : advance _ _ _ _ |- _ =>
            apply Hread in Hnext as [He ->]; try discriminate end.
        injection He as ->. split; first done. by apply Hdrop.
      - intros [-> ->]. eapply ReadError; [by apply Hread|by apply Hdrop]. }
    exact (iterate_at _ _ _ _ _ Hstep _ _).
  Qed.

  Lemma store_error_at x it w key mid e failed closed after :
    effect_at (advance it) w (Returned (Some key)) mid ->
    effect_at (put x key) mid (Raised e) failed ->
    (forall last, drop it (Some e) failed last <-> last = closed) ->
    (forall last, drop key (Some e) closed last <-> last = after) ->
    effect_at (drain m x it) w (Raised e) after.
  Proof.
    intros Hread Hstore Hclose Hdrop out last.
    have Hstep : effect_at (consume_step m x it tt) w (Raised e) after.
    { intros r end'. split.
      - intros H. inversion H; subst;
          match goal with Hnext : advance _ _ _ _ |- _ =>
            apply Hread in Hnext as [He ->]; try discriminate end;
          injection He as ->;
          match goal with Hins : put _ _ _ _ _ |- _ =>
            apply Hstore in Hins as [He ->]; try discriminate end.
        injection He as ->.
        match goal with Hrelease : drop _ _ failed _ |- _ =>
          apply Hclose in Hrelease as -> end.
        split; first done. by apply Hdrop.
      - intros [-> ->]. eapply StoreError;
          [by apply Hread|by apply Hstore|by apply Hclose|by apply Hdrop]. }
    exact (iterate_at _ _ _ _ _ Hstep _ _).
  Qed.

  Lemma advance_at x it w key mid accepted after out last :
    effect_at (advance it) w (Returned (Some key)) mid ->
    effect_at (put x key) mid (Returned tt) accepted ->
    (forall next, drop key None accepted next <-> next = after) ->
    effect_at (drain m x it) after out last ->
    effect_at (drain m x it) w out last.
  Proof.
    intros Hread Hstore Hdrop Htail r end'.
    have Hstep : effect_at (consume_step m x it tt) w (Returned (inl tt)) after.
    { intros reply next. split.
      - intros H. inversion H; subst;
          match goal with Hnext : advance _ _ _ _ |- _ =>
            apply Hread in Hnext as [He ->]; try discriminate end;
          injection He as ->;
          match goal with Hins : put _ _ _ _ _ |- _ =>
            apply Hstore in Hins as [He ->]; try discriminate end.
        split; first done. by apply Hdrop.
      - intros [-> ->]. eapply Continue;
          [by apply Hread|by apply Hstore|by apply Hdrop]. }
    rewrite /drain (iterate_at _ _ _ _ _ Hstep). apply Htail.
  Qed.
End Trace.
