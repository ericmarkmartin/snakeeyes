From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Language Bounds Named Lowering Simulation.

Section Correspondence.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Implicit Types (p q : named_process Name Id F) (c d : process Id F).
  Local Notation source := (named_machine (Name := Name) m).
  Local Notation target := (palladium m).
  Local Notation before := (nsteps (Λ := source)).
  Local Notation after := (nsteps (Λ := target)).

  Lemma named_singleton p σ κ ρ :
    step (Λ := source) ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ named_step m p σ q τ.
  Proof.
    intros [e1 σ1 e2 σ2 forks prefix suffix He -> (-> & -> & Hstep)].
    destruct prefix as [|a prefix]; simpl in He.
    - injection He as -> <- <-. by exists e2, σ2.
    - injection He as _ Hcontra _. by destruct prefix.
  Qed.

  (* The two machines take the same number of steps. Both directions
     preserve the world and indicator after every step. *)
  Theorem lower_forward_steps p c σ n κ ρ :
    lower_process p = Some c -> before n ([p],σ) κ ρ ->
    ∃ q d τ, ρ = ([q],τ) ∧ lower_process q = Some d ∧ after n ([c],σ) κ ([d],τ).
  Proof.
    remember ([p],σ) as start. intros Hlower Hsteps. revert p c σ Hlower Heqstart.
    induction Hsteps as [start|n start middle stop obs rest Hstep _ IH];
      intros p c σ Hlower ->.
    - exists p, c, σ. split; first done. split; first done.
      exact (nsteps_refl (Λ := target) ([c],σ)).
    - apply named_singleton in Hstep as (q & τ & -> & -> & Hstep).
      destruct (lower_forward m _ _ _ _ _ Hlower Hstep) as (d & Htarget & Hd).
      destruct (IH q d τ Hd eq_refl) as (r & e & υ & -> & Hr & Hrest).
      exists r, e, υ. split; first done. split; first done.
      eapply (nsteps_l (Λ := target) _ _ ([d],τ) _ [] _); last exact Hrest.
      eapply (step_atomic (Λ := target) _ _ _ _ [] [] []); done.
  Qed.

  Theorem lower_backward_steps p c σ n κ ρ :
    lower_process p = Some c -> after n ([c],σ) κ ρ ->
    ∃ q d τ, ρ = ([d],τ) ∧ lower_process q = Some d ∧ before n ([p],σ) κ ([q],τ).
  Proof.
    remember ([c],σ) as start. intros Hlower Hsteps. revert p c σ Hlower Heqstart.
    induction Hsteps as [start|n start middle stop obs rest Hstep _ IH];
      intros p c σ Hlower ->.
    - exists p, c, σ. split; first done. split; first done.
      exact (nsteps_refl (Λ := source) ([p],σ)).
    - apply one_instruction in Hstep as (d & τ & -> & -> & Hstep).
      destruct (lower_backward m _ _ _ _ _ Hlower Hstep) as (q & Hsource & Hq).
      destruct (IH q d τ Hq eq_refl) as (r & e & υ & -> & Hr & Hrest).
      exists r, e, υ. split; first done. split; first done.
      eapply (nsteps_l (Λ := source) _ _ ([q],τ) _ [] _); last exact Hrest.
      eapply (step_atomic (Λ := source) _ _ _ _ [] [] []); done.
  Qed.

  Lemma same_result p c :
    lower_process p = Some c -> named_finished p = finished c.
  Proof. destruct p; intros H; palladium_invert_lower H; done. Qed.

  Lemma lower_not_stuck p c σ :
    lower_process p = Some c ->
    (not_stuck (Λ := source) p σ <-> not_stuck (Λ := target) c σ).
  Proof.
    intros H. have Heq := same_result _ _ H. split.
    - intros [[v Hv]|(κ & q & τ & forks & _ & _ & Hs)].
      + left. exists v. exact (eq_trans (eq_sym Heq) Hv).
      + destruct (lower_forward m _ _ _ _ _ H Hs) as (d & Hd & _).
        right. apply reducible_iff. by exists d, τ.
    - intros [[v Hv]|Hr].
      + left. exists v. exact (eq_trans Heq Hv).
      + apply reducible_iff in Hr as (d & τ & Hd).
        destruct (lower_backward m _ _ _ _ _ H Hd) as (q & Hq & _).
        right. by exists [], q, τ, [].
  Qed.

  (* No determinism assumption is needed for this equivalence. A bad
     outcome or a stuck instruction in either machine corresponds to
     the same failure in the other. *)
  Theorem lower_adequacy p c σ (φ : outcome Id -> machine_state W Id -> Prop) :
    lower_process p = Some c ->
    (adequate (Λ := source) NotStuck p σ φ <-> adequate (Λ := target) NotStuck c σ φ).
  Proof.
    intros Hlower. split; intros Had; apply adequate_alt;
      intros threads final [n [κ Hsteps]]%erased_steps_nsteps.
    - destruct (lower_backward_steps _ _ _ _ _ _ Hlower Hsteps)
        as (q & d & τ & [= -> ->] & Hq & Hrun).
      have Hr : rtc (erased_step (Λ := source)) ([p],σ) ([q],τ).
      { apply erased_steps_nsteps. by exists n, κ. }
      split.
      + intros v tail [= -> <-]. have Hv := same_result _ _ Hq.
        destruct q; try discriminate. injection Hv as ->.
        exact (adequate_result _ _ _ _ Had [] _ _ Hr).
      + intros e _ He. apply list_elem_of_singleton in He as ->.
        apply (proj1 (lower_not_stuck q d τ Hq)).
        exact (adequate_not_stuck _ _ _ _ Had _ _ q eq_refl Hr (ltac:(by left))).
    - destruct (lower_forward_steps _ _ _ _ _ _ Hlower Hsteps)
        as (q & d & τ & [= -> ->] & Hq & Hrun).
      have Hr : rtc (erased_step (Λ := target)) ([c],σ) ([d],τ).
      { apply erased_steps_nsteps. by exists n, κ. }
      split.
      + intros v tail [= -> <-]. have Hv := same_result _ _ Hq.
        destruct d; try discriminate. injection Hv as <-.
        exact (adequate_result _ _ _ _ Had [] _ _ Hr).
      + intros e _ He. apply list_elem_of_singleton in He as ->.
        apply (proj2 (lower_not_stuck q d τ Hq)).
        exact (adequate_not_stuck _ _ _ _ Had _ _ d eq_refl Hr (ltac:(by left))).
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
