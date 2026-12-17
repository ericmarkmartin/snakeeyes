From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram.

(* An executable summary can carry observations of a particular
   implementation. Projecting away those observations gives the same
   public result and world for every initial trace. *)
Section Trace.
  Context {W Aux A E : Type}.
  Local Notation state := (W * Aux)%type.
  Implicit Types (step : effect W A E) (f : program state A E).

  Definition predicts step f :=
    ∀ w log, let '(out,(t,_)) := f (w,log) in effect_at step w out t.
  Definition erase_trace (initial : Aux) f : program W A E :=
    λ w, ((f (w,initial)).1,(f (w,initial)).2.1).

  Lemma erase_prediction initial step f :
    predicts step f -> implements step (erase_trace initial f).
  Proof.
    intros H w. specialize (H w initial). unfold erase_trace.
    by destruct (f (w,initial)) as [out [t log]].
  Qed.

  Lemma predict_if step (other : effect W A E) f :
    (∀ w r t, step w r t <-> other w r t) ->
    predicts other f -> predicts step f.
  Proof.
    intros H Hrun w log. specialize (Hrun w log).
    destruct (f (w,log)) as [out [after trace]]. intros r t. rewrite H. apply Hrun.
  Qed.

End Trace.

Section Chain.
  Context {W Aux A B E : Type}.

  Lemma predict_chain (step : effect W A E) (next : A -> effect W B E)
      (f : program (W * Aux) A E) k :
    predicts step f -> (∀ x, predicts (next x) (k x)) ->
    predicts (chain step next) (bind f k).
  Proof.
    intros Hstep Hnext w log. specialize (Hstep w log). unfold bind.
    destruct (f (w,log)) as [[x|e] [v aux]].
    - specialize (Hnext x v aux). destruct (k x (v,aux)) as [r [u more]].
      by eapply chain_success_at.
    - by apply chain_error_at.
  Qed.
End Chain.
