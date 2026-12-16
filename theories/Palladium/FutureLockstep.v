From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Lockstep.

(* Unlike a relation between code fragments, a proof about a
   suspended continuation can depend on the runtime state in which
   its nested call returns. The machines here share their terms. *)
Section Lockstep.
  Context {T V S : Type}.
  Variable a b : sequential T V S.
  Variable inv : T -> S -> Prop.
  Local Notation source := (sequential_language a).
  Local Notation target := (sequential_language b).

  Definition follows_steps :=
    ∀ p σ q τ, inv p σ -> advance a p σ q τ -> advance b p σ q τ ∧ inv q τ.

  Lemma follows_prefix p σ n κ ρ :
    follows_steps -> inv p σ -> nsteps (Λ:=source) n ([p],σ) κ ρ ->
    nsteps (Λ:=target) n ([p],σ) κ ρ ∧ ∃ q τ, ρ = ([q],τ) ∧ inv q τ.
  Proof.
    intros Hsim Hp Hsteps. remember ([p],σ) as start.
    revert p σ Hp Heqstart. induction Hsteps as
      [start|n start middle stop obs rest Hstep _ IH]; intros p σ Hp ->.
    - split; [exact (nsteps_refl (Λ:=target) ([p],σ))|by exists p, σ].
    - apply (sequential_step a) in Hstep as (q & τ & -> & -> & H).
      destruct (Hsim _ _ _ _ Hp H) as [Htarget Hq].
      destruct (IH q τ Hq eq_refl) as [Hsteps Hlast]. split; last done.
      eapply (nsteps_l (Λ:=target) _ _ ([q],τ) _ [] _); last exact Hsteps.
      eapply (step_atomic (Λ:=target) _ _ _ _ [] [] []); done.
  Qed.
End Lockstep.

Section Adequacy.
  Context {T V S : Type}.
  Variable a b : sequential T V S.
  Variable inv : T -> S -> Prop.
  Local Notation source := (sequential_language a).
  Local Notation target := (sequential_language b).

  Theorem follows_adequacy p σ post :
    (∀ q, result_of a q = result_of b q) ->
    follows_steps a b inv -> follows_steps b a inv -> inv p σ ->
    adequate (Λ:=source) NotStuck p σ post ->
    adequate (Λ:=target) NotStuck p σ post.
  Proof.
    intros Hvalues Hforward Hback Hp Hsafe.
    apply adequate_alt. intros threads final [n [κ Hrun]]%erased_steps_nsteps.
    destruct (follows_prefix b a inv p σ _ _ _ Hback Hp Hrun)
      as [Hsteps [q [τ [Heq Hq]]]]. injection Heq as -> ->.
    have Hrtc : rtc (erased_step (Λ:=source)) ([p],σ) ([q],τ).
    { apply erased_steps_nsteps. by exists n, κ. }
    split.
    - intros v tail [= Hvalue _].
      have Hv : result_of a q = Some v.
      { rewrite Hvalues Hvalue. exact (to_of_val (Λ:=target) v). }
      apply (of_to_val (Λ:=source) q v) in Hv as <-.
      exact (adequate_result _ _ _ _ Hsafe [] _ _ Hrtc).
    - intros e _ He. apply list_elem_of_singleton in He as ->.
      destruct (adequate_not_stuck _ _ _ _ Hsafe _ _ q eq_refl Hrtc (ltac:(by left)))
        as [[v Hv]|(obs & r & υ & forks & _ & _ & Hadvance)].
      + left. exists v. exact (eq_trans (eq_sym (Hvalues _)) Hv).
      + destruct (Hforward _ _ _ _ Hq Hadvance). right. by exists [], r, υ, [].
  Qed.
End Adequacy.
