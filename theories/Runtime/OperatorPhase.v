From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Operators.

(* A phase can enter its continuation only through a consumed
   NotImplemented (or a missing slot). A Python None is a value. *)
Section Phase.
  Context {W O S E : Type}.
  Variable invoke : S -> effect W (option O) E.
  Variable otherwise : effect W O E.

  Definition or_else (first : effect W (option O) E) (rest : effect W O E) : effect W O E :=
    λ w out after,
      (exists value, out = Returned value /\ first w (Returned (Some value)) after) \/
      (exists e, out = Raised e /\ first w (Raised e) after) \/
      (exists mid, first w (Returned None) mid /\ rest mid out after).

  Lemma phase_empty w out after :
    phase invoke [] w otherwise out after <-> otherwise w out after.
  Proof.
    split.
    - intros Hrun. inversion Hrun as [v last Hbad|e last Hbad|mid r last Hstep Hnext]; subst;
        [inversion Hbad|inversion Hbad|inversion Hstep; subst; done].
    - intros Hrun. eapply PhaseNext; [constructor|done].
  Qed.

  Lemma phase_step s rest w out after :
    phase invoke (s::rest) w otherwise out after <->
    or_else (invoke s) (λ first, phase invoke rest first otherwise) w out after.
  Proof.
    split.
    - intros Hrun. destruct Hrun as [v last Hstep|e last Hstep|mid r last Hstep Hnext].
      + inversion Hstep; subst.
        * left. by exists v.
        * right. right. eexists. split; first eassumption. by apply PhaseValue.
      + inversion Hstep; subst.
        * right. left. by exists e.
        * right. right. eexists. split; first eassumption. by apply PhaseError.
      + inversion Hstep; subst.
        right. right. eexists. split; first eassumption. eapply PhaseNext; eassumption.
    - intros [(v & -> & Hvalue)|[(e & -> & Herror)|(mid & Hdecline & Htail)]].
      + apply PhaseValue, Accepted. done.
      + apply PhaseError, Failed. done.
      + destruct Htail as [v last Hstep|e last Hstep|next r last Hstep Hnext].
        * apply PhaseValue. eapply Declined; eassumption.
        * apply PhaseError. eapply Declined; eassumption.
        * eapply PhaseNext; [eapply Declined; eassumption|done].
  Qed.

  Lemma selected_first s rest w out after :
    (forall mid, ~invoke s w (Returned None) mid) ->
    phase invoke (s::rest) w otherwise out after ->
    match out with
    | Returned v => invoke s w (Returned (Some v)) after
    | Raised e => invoke s w (Raised e) after
    end.
  Proof.
    intros Hfirst Hrun. apply phase_step in Hrun.
    destruct Hrun as [(v & -> & Hvalue)|[(e & -> & Herror)|(mid & Hbad & _)]];
      [done|done|exfalso; exact (Hfirst mid Hbad)].
  Qed.

  Lemma selected_decline s rest w out after :
    (forall r mid, invoke s w r mid -> r = Returned None) ->
    phase invoke (s::rest) w otherwise out after <->
      exists mid, invoke s w (Returned None) mid /\ phase invoke rest mid otherwise out after.
  Proof.
    intros Hnone. rewrite phase_step. split; last by right; right.
    intros [(v & _ & Hvalue)|[(e & _ & Herror)|Hdeclined]]; last done.
    - specialize (Hnone _ _ Hvalue). discriminate.
    - specialize (Hnone _ _ Herror). discriminate.
  Qed.
End Phase.
