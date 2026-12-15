From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionFilter.

(* A deterministic implementation of a relational effect. Every step
   returns its actual world, including the steps that raise. *)
Definition program (W A E : Type) := W -> (api_result A E * W)%type.

Section Program.
  Context {W A E : Type}.
  Implicit Types (f : program W A E) (step : effect W A E).
  Definition related f : effect W A E := fun w out after =>
    out = (f w).1 /\ after = (f w).2.

  Definition implements step f := forall w, effect_at step w (f w).1 (f w).2.

  Lemma related_ok f : implements (related f) f.
  Proof. by intros w r after. Qed.

  Definition ret (x : A) : program W A E := fun w => (Returned x,w).
  Lemma ret_ok x : implements (succeed x) (ret x).
  Proof. by intros w r after. Qed.

  Definition fail (raise : W -> E * W) : program W A E :=
    fun w => (Raised (raise w).1,(raise w).2).
  Definition reported (raise : W -> E * W) w e last :=
    e = (raise w).1 /\ last = (raise w).2.

  Lemma fail_ok raise : implements (reject (reported raise)) (fail raise).
  Proof.
    intros w out after. split.
    - intros (e & -> & -> & ->). done.
    - intros [-> ->]. by exists (raise w).1.
  Qed.

End Program.

Section Composition.
  Context {W A B E O : Type}.
  Implicit Types (f : program W A E) (step : effect W A E).

  Definition bind f (k : A -> program W B E) : program W B E := fun w =>
    match f w with
    | (Returned x,mid) => k x mid
    | (Raised e,mid) => (Raised e,mid)
    end.

  Lemma bind_ok step f (next : A -> effect W B E) k :
    implements step f -> (forall x, implements (next x) (k x)) ->
    implements (chain step next) (bind f k).
  Proof.
    intros Hfirst Hthen w. have Hrun := Hfirst w. rewrite /bind.
    destruct (f w) as [[v|e] mid]; simpl in Hrun.
    - exact (chain_success_at step next v w mid _ _ Hrun (Hthen v mid)).
    - exact (chain_error_at step next e w mid Hrun).
  Qed.

  Definition cleanup_with (release : O -> option E -> W -> W) x f : program W A E :=
    fun w => ((f w).1,release x (pending (f w).1) (f w).2).
  Definition released (release : O -> option E -> W -> W) x err w last := last = release x err w.

  Lemma cleanup_ok release x step f :
    implements step f -> implements (cleanup (released release) x step) (cleanup_with release x f).
  Proof.
    intros Hstep w. exact (cleanup_at step (released release) x w _ _
      (release x (pending (f w).1) (f w).2) (Hstep w) ltac:(by intros)).
  Qed.
End Composition.

Section Filter.
  Context {W A E : Type}.
  Variable test : E -> bool.
  Variable dismiss : E -> W -> W.
  Local Notation clear := (fun e w last => last = dismiss e w).

  Definition recover (f : program W (option A) E) : program W (option A) E := fun w =>
    match f w with
    | (Raised e,mid) => if test e then (Returned None,dismiss e mid) else (Raised e,mid)
    | answer => answer
    end.

  Lemma recover_ok action f :
    implements action f -> implements (filter_exception test clear action) (recover f).
  Proof.
    intros Hrun w out last. rewrite (filter_at _ _ _ _ _ _ _ _ (Hrun w)) /recover.
    destruct (f w) as [[v|e] mid]; first done. rewrite /=. by destruct (test e).
  Qed.

  Definition attempt f := recover (bind f (fun x => ret (Some x))).

  Lemma attempt_ok action f :
    implements action f -> implements (catch_missing test clear action) (attempt f).
  Proof.
    intros Hrun. apply recover_ok. apply bind_ok; first done.
    intros x. apply ret_ok.
  Qed.
End Filter.
