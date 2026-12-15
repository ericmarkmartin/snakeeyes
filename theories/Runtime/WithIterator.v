From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* Opening, taking a snapshot, and estimating are distinct boundaries.
   The estimate is taken on the original source. The snapshot records
   exactly what the consumer commits to before the estimate can reenter. *)
Section WithIterator.
  Context {W O M N A E : Type}.
  Variable get : O -> effect W O E.
  Variable capture : W -> O -> M.
  Variable hint : O -> effect W N E.
  Variable serve : O -> M -> N -> effect W A E.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition work src it token := chain (hint src) (serve it token).
  Definition prepared src it : effect W A E :=
    λ w, cleanup release it (work src it (capture w it)) w.
  Definition using_iterator src := chain (get src) (prepared src).

  (* A caller can restrict a worker contract to reachable worlds, and
     pass invariants through the open operation and estimating callback. *)
  Definition ready (admitted : O -> W -> Prop) it token n w :=
    exists src before mid, admitted src before /\
      get src before (Returned it) mid /\ capture mid it = token /\
      hint src mid (Returned n) w.

  Lemma open_error src w e after :
    effect_at (get src) w (Raised e) after ->
    effect_at (using_iterator src) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma opened_at src w it mid out done after :
    effect_at (get src) w (Returned it) mid ->
    effect_at (work src it (capture mid it)) mid out done ->
    (forall last, release it (pending out) done last <-> last = after) ->
    effect_at (using_iterator src) w out after.
  Proof.
    intros Hget Hwork Hrelease. apply (chain_success_at _ _ it w mid); first done.
    exact (cleanup_at _ release it _ _ done after Hwork Hrelease).
  Qed.

  Lemma hint_error src w it mid e done after :
    effect_at (get src) w (Returned it) mid ->
    effect_at (hint src) mid (Raised e) done ->
    (forall last, release it (Some e) done last <-> last = after) ->
    effect_at (using_iterator src) w (Raised e) after.
  Proof.
    intros Hget Hhint Hrelease. apply (opened_at src w it mid _ done after Hget); last done.
    by apply chain_error_at.
  Qed.

  Lemma served_at src w it mid n next out done after :
    effect_at (get src) w (Returned it) mid ->
    effect_at (hint src) mid (Returned n) next ->
    effect_at (serve it (capture mid it) n) next out done ->
    (forall last, release it (pending out) done last <-> last = after) ->
    effect_at (using_iterator src) w out after.
  Proof.
    intros Hget Hhint Hserve Hrelease. apply (opened_at src w it mid _ done after Hget); last done.
    exact (chain_success_at _ _ n mid next _ _ Hhint Hserve).
  Qed.
End WithIterator.
