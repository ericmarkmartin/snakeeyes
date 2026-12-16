From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Language Budget Decision DecisionScope DecisionTrace.

Section Observation.
  Context {W Id Slot Label F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Local Notation lang := (decision_machine m ask).

  (* A postcondition may retain extra information proved directly
     about a run, even if the original result analysis forgot it. *)
  Lemma decision_observation p σ (Φ Ψ : outcome Id -> machine_state W Id -> Prop) :
    adequate (Λ := lang) NotStuck p σ Φ ->
    (∀ k out τ, decision_run m ask p σ k out τ -> Φ out τ -> Ψ out τ) ->
    adequate (Λ := lang) NotStuck p σ Ψ.
  Proof.
    intros Hsafe Hobs. constructor; last exact (adequate_not_stuck _ _ _ _ Hsafe).
    intros threads τ out Hrun.
    have Hresult := adequate_result _ _ _ _ Hsafe threads τ out Hrun.
    apply erased_steps_nsteps in Hrun as (k & κ & Hsteps).
    destruct (counted_prefix lang decision_left (tests_counted m ask) _ _ _ _ _ Hsteps)
      as (q & υ & Heq & -> & _). injection Heq as _ -> _. by apply (Hobs k).
  Qed.

  Lemma decision_complete p σ φ :
    adequate (Λ := lang) NotStuck p σ φ ->
    ∃ k out τ, k <= decision_left p ∧ decision_run m ask p σ k out τ ∧ φ out τ.
  Proof.
    intros Hsafe. exact (counted_suffix lang decision_left (tests_counted m ask) _ _ _ Hsafe
      (decision_left p) p σ (le_n _) (rtc_refl _ _)).
  Qed.
End Observation.
