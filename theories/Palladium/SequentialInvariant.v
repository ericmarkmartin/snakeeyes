From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Lockstep SequentialSafety.

Section Invariant.
  Context {T V S : Type}.
  Variable m : sequential T V S.
  Local Notation lang := (sequential_language m).
  Variable post : V -> S -> Prop.

  Record safe_invariant (inv : T -> S -> Prop) : Prop := {
    invariant_result : ∀ v σ, inv (result_term m v) σ -> post v σ;
    invariant_progress : ∀ p σ, inv p σ -> result_of m p = None ->
      ∃ q τ, advance m p σ q τ;
    invariant_step : ∀ p σ q τ, inv p σ -> advance m p σ q τ -> inv q τ
  }.

  Lemma adequate_invariant :
    safe_invariant (λ p σ, adequate (Λ:=lang) NotStuck p σ post).
  Proof.
    constructor.
    - intros v σ. apply (sequential_value_safe m).
    - intros p σ H Hactive. exact (proj1 (proj1 (sequential_advance_safe m _ _ _ Hactive) H)).
    - intros p σ q τ H Hmove.
      have Hactive : result_of m p = None.
      { eapply (val_stuck (Λ:=lang) p σ [] q τ []). done. }
      exact (proj2 (proj1 (sequential_advance_safe m _ _ _ Hactive) H) _ _ Hmove).
  Qed.

  Variable inv : T -> S -> Prop.
  Hypothesis H : safe_invariant inv.

  Lemma sequential_prefix p σ n κ ρ :
    nsteps (Λ:=lang) n ([p],σ) κ ρ -> inv p σ ->
    ∃ q τ, ρ = ([q],τ) ∧ inv q τ.
  Proof.
    remember ([p],σ) as start. intros Hrun. revert p σ Heqstart.
    induction Hrun as [start|n start middle stop obs rest Hstep _ IH]; intros p σ -> Hp.
    - by exists p,σ.
    - apply sequential_step in Hstep as (q & τ & -> & _ & Hmove).
      exact (IH q τ eq_refl (invariant_step _ H _ _ _ _ Hp Hmove)).
  Qed.

  Theorem invariant_adequacy p σ : inv p σ -> adequate (Λ:=lang) NotStuck p σ post.
  Proof.
    intros Hinit. apply adequate_alt.
    intros threads final [n [κ Hsteps]]%erased_steps_nsteps.
    destruct (sequential_prefix p σ n κ _ Hsteps Hinit) as (q & τ & [= -> ->] & Hq).
    split.
    - intros v tail [= -> _]. exact (invariant_result _ H _ _ Hq).
    - intros e _ He. apply list_elem_of_singleton in He as ->.
      destruct (result_of m q) as [v|] eqn:Hval.
      + left. by exists v.
      + destruct (invariant_progress _ H _ _ Hq Hval) as (z & υ & Hnext).
        right. by exists [],z,υ,[].
  Qed.
End Invariant.

Arguments invariant_result {_ _ _ _ _ _} _.
Arguments invariant_progress {_ _ _ _ _ _} _.
Arguments invariant_step {_ _ _ _ _ _} _.
