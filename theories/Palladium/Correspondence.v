From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Language Bounds Named Lowering Simulation Lockstep.

Section Correspondence.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Implicit Types (p q : named_process Name Id F) (c d : process Id F).
  Local Notation source := (named_machine (Name := Name) m).
  Local Notation target := (palladium m).
  Local Notation before := (nsteps (Λ := source)).
  Local Notation after := (nsteps (Λ := target)).

  Local Definition named_side := Sequential NamedFinished named_finished
    (named_step (Name := Name) m) (named_laws m).
  Local Definition indexed_side := Sequential Finished finished (transition m) (language_laws m).
  Local Definition compiled p c := lower_process p = Some c.

  Local Lemma forward : simulates named_side indexed_side compiled.
  Proof. intros p σ q τ c. exact (lower_forward m p σ q τ c). Qed.

  Local Lemma backward : simulates indexed_side named_side (λ c p, compiled p c).
  Proof. intros c σ d τ p. exact (lower_backward m p σ c d τ). Qed.

  Lemma named_singleton p σ κ ρ :
    step (Λ := source) ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ named_step m p σ q τ.
  Proof.
    apply (sequential_step named_side).
  Qed.

  (* The two machines take the same number of steps. Both directions
     preserve the world and indicator after every step. *)
  Theorem lower_forward_steps p c σ n κ ρ :
    lower_process p = Some c -> before n ([p],σ) κ ρ ->
    ∃ q d τ, ρ = ([q],τ) ∧ lower_process q = Some d ∧ after n ([c],σ) κ ([d],τ).
  Proof.
    apply (simulate_steps named_side indexed_side compiled); exact forward.
  Qed.

  Theorem lower_backward_steps p c σ n κ ρ :
    lower_process p = Some c -> after n ([c],σ) κ ρ ->
    ∃ q d τ, ρ = ([d],τ) ∧ lower_process q = Some d ∧ before n ([p],σ) κ ([q],τ).
  Proof.
    intros Hlower Hsteps.
    destruct (simulate_steps indexed_side named_side (λ c p, compiled p c)
      _ _ _ _ _ _ backward Hlower Hsteps) as (d & q & τ & -> & Hq & Hrun).
    by exists q, d, τ.
  Qed.

  Lemma same_result p c :
    lower_process p = Some c -> named_finished p = finished c.
  Proof. destruct p; intros H; palladium_invert_lower H; done. Qed.

  Lemma lower_not_stuck p c σ :
    lower_process p = Some c ->
    (not_stuck (Λ := source) p σ <-> not_stuck (Λ := target) c σ).
  Proof.
    apply (lockstep_safety named_side indexed_side compiled same_result forward backward).
  Qed.

  (* No determinism assumption is needed for this equivalence. A bad
     outcome or a stuck instruction in either machine corresponds to
     the same failure in the other. *)
  Theorem lower_adequacy p c σ (φ : outcome Id -> machine_state W Id -> Prop) :
    lower_process p = Some c ->
    (adequate (Λ := source) NotStuck p σ φ <-> adequate (Λ := target) NotStuck c σ φ).
  Proof.
    apply (lockstep_adequacy named_side indexed_side compiled same_result forward backward).
  Qed.

  Corollary lift_lowered (xs : list (Name * Id)) (zs : list (Name * Z))
      (body : named Name F) (c : code F) σ (φ : outcome Id -> machine_state W Id -> Prop) :
    lower xs.*1 zs.*1 body = Some c ->
    adequate (Λ := target) NotStuck (InFrame xs.*2 zs.*2 c) σ φ ->
    adequate (Λ := source) NotStuck (NamedFrame xs zs body) σ φ.
  Proof.
    intros Hcode. have Hframe : lower_process (NamedFrame xs zs body) = Some (InFrame xs.*2 zs.*2 c).
    { by rewrite /lower_process Hcode. }
    apply (proj2 (lower_adequacy _ _ σ φ Hframe)).
  Qed.
End Correspondence.
