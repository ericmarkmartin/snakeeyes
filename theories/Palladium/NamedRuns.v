From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Language Named Correspondence.

Section Runs.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation machine := (named_machine (Name := Name) m).
  Local Notation steps := (language.nsteps (Λ := machine)).
  Implicit Types (p q : named_process Name Id F) (σ τ : machine_state W Id)
    (φ : outcome Id -> machine_state W Id -> Prop).

  Lemma named_prepend p σ q τ n ρ :
    named_step m p σ q τ ->
    steps n ([q],τ) [] ρ -> steps (S n) ([p],σ) [] ρ.
  Proof.
    intros Hstep Hrest.
    eapply (language.nsteps_l (Λ := machine) _ _ ([q],τ) _ [] _); last exact Hrest.
    eapply (step_atomic (Λ := machine) _ _ _ _ [] [] []); done.
  Qed.

  Lemma final_adequate out σ φ :
    φ out σ -> adequate (Λ := machine) NotStuck (NamedFinished out) σ φ.
  Proof.
    intros Hout. apply adequate_alt.
    intros threads after [n [κ Hsteps]]%erased_steps_nsteps.
    inversion Hsteps as [|k initial middle stop obs tail Hstep Hrest]; subst.
    - split.
      + by intros v ts [= <- _].
      + intros e _ He. apply list_elem_of_singleton in He as ->. by left; exists out.
    - destruct (named_singleton _ _ _ _ _ Hstep) as (q & τ & _ & _ & Hbad).
      inversion Hbad.
  Qed.

  Lemma frame_adequate xs zs body σ φ :
    (∃ q τ, named_step m (NamedFrame xs zs body) σ q τ) ->
    (∀ q τ, named_step m (NamedFrame xs zs body) σ q τ ->
      adequate (Λ := machine) NotStuck q τ φ) ->
    adequate (Λ := machine) NotStuck (NamedFrame xs zs body) σ φ.
  Proof.
    intros (q & τ & Hready) Hnext. apply adequate_alt.
    intros threads after [n [κ Hsteps]]%erased_steps_nsteps.
    inversion Hsteps as [|k initial middle stop obs tail Hstep Hrest]; subst.
    - split.
      + by intros v ts [=].
      + intros e _ He. apply list_elem_of_singleton in He as ->.
        right. by exists [], q, τ, [].
    - destruct (named_singleton _ _ _ _ _ Hstep) as (r & υ & -> & -> & Hr).
      apply ((proj1 (adequate_alt _ _ _ _)) (Hnext r υ Hr)).
      apply erased_steps_nsteps. by exists k, tail.
  Qed.
End Runs.
