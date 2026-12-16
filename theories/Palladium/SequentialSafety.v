From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Lockstep.

(* In a sequential machine a non-value must have a successor, and
   every one of its possible successors must satisfy the same
   postcondition. No determinism or termination is required. *)
Section Steps.
  Context {T V S : Type}.
  Variable m : sequential T V S.
  Local Notation lang := (sequential_language m).
  Local Notation safe := (adequate (Λ := lang) NotStuck).
  Implicit Types (p q : T) (v : V) (σ τ : S) (φ : V -> S -> Prop).

  Lemma sequential_value_safe v σ φ :
    safe (result_term m v) σ φ <-> φ v σ.
  Proof.
    split; first by intros H; apply (adequate_result _ _ _ _ H []).
    intros Hout. apply adequate_alt.
    intros threads after [n [κ Hsteps]]%erased_steps_nsteps.
    inversion Hsteps as [|k initial middle stop obs tail Hstep Hrest]; subst.
    - split.
      + intros z ts [= He _]. change (of_val (l := lang) v = of_val (l := lang) z) in He.
        by apply (inj (of_val (l := lang))) in He as ->.
      + intros e _ He. apply list_elem_of_singleton in He as ->.
        left. exists v. apply (to_of_val (Λ := lang)).
    - destruct (sequential_step m _ _ _ _ Hstep) as (q & τ & _ & _ & Hbad).
      have Hprim : prim_step (l := lang) (result_term m v) σ [] q τ [] by done.
      by apply val_stuck in Hprim; rewrite to_of_val in Hprim.
  Qed.

  Lemma sequential_advance_safe p σ φ :
    result_of m p = None ->
    (safe p σ φ <-> (∃ q τ, advance m p σ q τ) ∧
      ∀ q τ, advance m p σ q τ -> safe q τ φ).
  Proof.
    intros Hpending. split.
    - intros Hsafe. split.
      + destruct (adequate_not_stuck _ _ _ _ Hsafe _ _ p eq_refl (rtc_refl _ _)
          (ltac:(by left))) as [[v Hv]|(κ & q & τ & forks & _ & _ & Hstep)].
        * change (result_of m p = Some v) in Hv. congruence.
        * by exists q, τ.
      + intros q τ Hstep. apply adequate_alt. intros threads after Hrun.
        apply ((proj1 (adequate_alt _ _ _ _)) Hsafe).
        eapply rtc_l; last exact Hrun. exists [].
        by eapply (step_atomic (Λ := lang) _ _ _ _ [] [] []).
    - intros [(q & τ & Hready) Hnext]. apply adequate_alt.
      intros threads after [n [κ Hsteps]]%erased_steps_nsteps.
      inversion Hsteps as [|k initial middle stop obs tail Hstep Hrest]; subst.
      + split.
        * intros v ts [= -> _]. change (to_val (of_val (l := lang) v) = None) in Hpending.
          by rewrite to_of_val in Hpending.
        * intros e _ He. apply list_elem_of_singleton in He as ->.
          right. by exists [], q, τ, [].
      + destruct (sequential_step m _ _ _ _ Hstep) as (r & υ & -> & -> & Hr).
        apply ((proj1 (adequate_alt _ _ _ _)) (Hnext r υ Hr)).
        apply erased_steps_nsteps. by exists k, tail.
  Qed.
End Steps.
