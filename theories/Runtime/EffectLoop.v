From Stdlib Require Import ssreflect.
From stdpp Require Import base tactics.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* One step can advance to a new cursor, produce an answer or raise.
   The relation describes finite executions without a retry bound. *)
Section Iterate.
  Context {W C A E : Type}.
  Variable step : C -> effect W (C + A) E.

  Inductive iterate : C -> effect W A E :=
  | Advance c w next mid out after :
      step c w (Returned (inl next)) mid ->
      iterate next mid out after -> iterate c w out after
  | Finish c w answer after :
      step c w (Returned (inr answer)) after -> iterate c w (Returned answer) after
  | Fail c w e after :
      step c w (Raised e) after -> iterate c w (Raised e) after.

  Definition resume (decision : api_result (C + A) E) : effect W A E :=
    match decision with
    | Returned (inl next) => iterate next
    | Returned (inr answer) => succeed answer
    | Raised e => λ w out after, out = Raised e /\ after = w
    end.

  Lemma iterate_at c w decision mid :
    effect_at (step c) w decision mid ->
    forall out after, iterate c w out after <-> resume decision mid out after.
  Proof.
    intros Hstep out after. split.
    - intros Hrun. inversion Hrun; subst;
        match goal with H : step _ _ _ _ |- _ => apply Hstep in H as [<- ->] end; done.
    - destruct decision as [[next|answer]|e].
      + intros Htail. eapply Advance; [by apply Hstep|exact Htail].
      + intros [-> ->]. apply Finish. by apply Hstep.
      + intros [-> ->]. apply Fail. by apply Hstep.
  Qed.

  Lemma never_exits (again : C -> W -> Prop) :
    (forall c w out after, again c w -> step c w out after ->
      exists next, out = Returned (inl next) /\ again next after) ->
    forall c w out after, again c w -> ~iterate c w out after.
  Proof.
    intros Hretry c w out after Hstart Hrun. revert Hstart.
    induction Hrun as [c w next mid out after Hstep Htail IH|c w answer after Hstep|c w e after Hstep];
      intros Hstart; destruct (Hretry _ _ _ _ Hstart Hstep) as (next' & He & Hagain);
      try discriminate.
    injection He as ->. by apply IH.
  Qed.

  Variable start : W -> C.
  Variable valid : W -> Prop.
  Definition run_from : effect W A E := λ w, iterate (start w) w.

  Inductive reached : C -> W -> Prop :=
  | Beginning w : valid w -> reached (start w) w
  | Continuing c w next mid :
      reached c w -> step c w (Returned (inl next)) mid -> reached next mid.

  Lemma final_step w answer after :
    valid w -> run_from w (Returned answer) after ->
    exists c mid, reached c mid /\ step c mid (Returned (inr answer)) after.
  Proof.
    intros Hvalid Hrun. unfold run_from in Hrun.
    have Hreach := Beginning w Hvalid. remember (start w) as c. clear Heqc Hvalid.
    remember (Returned answer) as out. revert Hreach Heqout.
    induction Hrun; intros Hreach He; last discriminate.
    - apply IHHrun; last done. eapply Continuing; eassumption.
    - injection He as ->. by exists c,w.
  Qed.

  Lemma run_from_at w decision mid :
    effect_at (step (start w)) w decision mid ->
    forall out after, run_from w out after <-> resume decision mid out after.
  Proof. exact (iterate_at _ _ _ _). Qed.
End Iterate.
