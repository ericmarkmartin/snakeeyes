From iris.program_logic Require Import adequacy.

(* One proof covers both named lowering passes. Matched executions
   have identical observations, step counts and concrete states. *)
Definition quiet {T S} (moves : T -> S -> T -> S -> Prop)
    p σ (obs : list unit) q τ forks :=
  obs = [] ∧ forks = ([] : list T) ∧ moves p σ q τ.

Record sequential (T V S : Type) := Sequential {
  result_term : V -> T;
  result_of : T -> option V;
  advance : T -> S -> T -> S -> Prop;
  sequential_laws : LanguageMixin result_term result_of (quiet advance)
}.
Arguments Sequential {T V S} _ _ _ _.
Arguments result_term {T V S} _ _.
Arguments result_of {T V S} _ _.
Arguments advance {T V S} _ _ _ _ _.
Arguments sequential_laws {T V S} _.

Definition sequential_language {T V S} (m : sequential T V S) := Language (sequential_laws m).

Section Single.
  Context {T V S : Type}.
  Variable m : sequential T V S.

  Lemma sequential_step p σ κ ρ :
    step (Λ := sequential_language m) ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ advance m p σ q τ.
  Proof.
    intros [e1 σ1 e2 σ2 forks prefix suffix He -> (-> & -> & Hstep)].
    destruct prefix as [|a prefix]; simpl in He.
    - injection He as -> <- <-. by exists e2, σ2.
    - injection He as _ Hcontra _. by destruct prefix.
  Qed.
End Single.

Section Direction.
  Context {A B V S : Type}.
  Variable a : sequential A V S.
  Variable b : sequential B V S.
  Variable R : A -> B -> Prop.
  Local Notation source := (sequential_language a).
  Local Notation target := (sequential_language b).

  Definition simulates :=
    ∀ p σ q τ c, R p c -> advance a p σ q τ ->
      ∃ d, advance b c σ d τ ∧ R q d.
  Definition agrees := ∀ p c, R p c -> result_of a p = result_of b c.

  Theorem simulate_steps p c σ n κ ρ :
    simulates -> R p c -> nsteps (Λ := source) n ([p],σ) κ ρ ->
    ∃ q d τ, ρ = ([q],τ) ∧ R q d ∧ nsteps (Λ := target) n ([c],σ) κ ([d],τ).
  Proof.
    remember ([p],σ) as start. intros Hsim Hlower Hsteps. revert p c σ Hlower Heqstart.
    induction Hsteps as [start|n start middle stop obs rest Hstep _ IH];
      intros p c σ Hlower ->.
    - exists p, c, σ. split; first done. split; first done.
      exact (nsteps_refl (Λ := target) ([c],σ)).
    - apply sequential_step in Hstep as (q & τ & -> & -> & Hstep).
      destruct (Hsim _ _ _ _ _ Hlower Hstep) as (d & Htarget & Hd).
      destruct (IH q d τ Hd eq_refl) as (r & e & υ & -> & Hr & Hrest).
      exists r, e, υ. split; first done. split; first done.
      eapply (nsteps_l (Λ := target) _ _ ([d],τ) _ [] _); last exact Hrest.
      eapply (step_atomic (Λ := target) _ _ _ _ [] [] []); done.
  Qed.

  Lemma simulate_safety p c σ :
    agrees -> simulates -> R p c ->
    not_stuck (Λ := source) p σ -> not_stuck (Λ := target) c σ.
  Proof.
    intros Hval Hsim HR [[v Hv]|(κ & q & τ & forks & _ & _ & Hs)].
    - left. exists v. exact (eq_trans (eq_sym (Hval _ _ HR)) Hv).
    - destruct (Hsim _ _ _ _ _ HR Hs) as (d & Hd & _).
      right. by exists [], d, τ, [].
  Qed.
End Direction.

Section Both.
  Context {A B V S : Type}.
  Variable a : sequential A V S.
  Variable b : sequential B V S.
  Variable R : A -> B -> Prop.
  Local Notation source := (sequential_language a).
  Local Notation target := (sequential_language b).
  Local Notation back := (λ c p, R p c).
  Hypothesis Hval : agrees a b R.
  Hypothesis Hforward : simulates a b R.
  Hypothesis Hback : simulates b a back.

  Lemma lockstep_safety p c σ :
    R p c -> (not_stuck (Λ := source) p σ <-> not_stuck (Λ := target) c σ).
  Proof.
    intros HR. split.
    - exact (simulate_safety a b R p c σ Hval Hforward HR).
    - apply (simulate_safety b a back c p σ); [ |done|done].
      intros d q H. symmetry. by apply Hval.
  Qed.

  Theorem lockstep_adequacy p c σ (φ : V -> S -> Prop) :
    R p c ->
    (adequate (Λ := source) NotStuck p σ φ <-> adequate (Λ := target) NotStuck c σ φ).
  Proof.
    intros Hlower. split; intros Had; apply adequate_alt;
      intros threads final [n [κ Hsteps]]%erased_steps_nsteps.
    - destruct (simulate_steps b a back _ _ _ _ _ _ Hback Hlower Hsteps)
        as (d & q & τ & [= -> ->] & Hq & Hrun).
      have Hr : rtc (erased_step (Λ := source)) ([p],σ) ([q],τ).
      { apply erased_steps_nsteps. by exists n, κ. }
      split.
      + intros v tail [= -> <-].
        have Hv : to_val (l := source) q = Some v := eq_trans (Hval _ _ Hq) (to_of_val (Λ := target) _).
        apply (of_to_val (Λ := source) q v) in Hv as <-. exact (adequate_result _ _ _ _ Had [] _ _ Hr).
      + intros e _ He. apply list_elem_of_singleton in He as ->.
        apply (proj1 (lockstep_safety q d τ Hq)).
        exact (adequate_not_stuck _ _ _ _ Had _ _ q eq_refl Hr (ltac:(by left))).
    - destruct (simulate_steps a b R _ _ _ _ _ _ Hforward Hlower Hsteps)
        as (q & d & τ & [= -> ->] & Hq & Hrun).
      have Hr : rtc (erased_step (Λ := target)) ([c],σ) ([d],τ).
      { apply erased_steps_nsteps. by exists n, κ. }
      split.
      + intros v tail [= -> <-].
        have Hv : to_val (l := target) d = Some v := eq_trans (eq_sym (Hval _ _ Hq)) (to_of_val (Λ := source) _).
        apply (of_to_val (Λ := target) d v) in Hv as <-. exact (adequate_result _ _ _ _ Had [] _ _ Hr).
      + intros e _ He. apply list_elem_of_singleton in He as ->.
        apply (proj2 (lockstep_safety q d τ Hq)).
        exact (adequate_not_stuck _ _ _ _ Had _ _ d eq_refl Hr (ltac:(by left))).
  Qed.
End Both.
