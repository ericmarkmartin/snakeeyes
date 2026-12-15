From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.

(* A common completion argument for finite instruction trees. The
   operational premise excludes forks and observations and decreases
   a natural-number budget on every primitive step. *)
Section Budget.
  Variable L : language.
  Variable cost : expr L -> nat.
  Local Notation steps := (nsteps (Λ := L)).
  Local Notation run := (rtc (erased_step (Λ := L))).

  Definition counted :=
    ∀ p σ κ q τ forks, prim_step (l := L) p σ κ q τ forks ->
      κ = [] ∧ forks = [] ∧ cost q < cost p.

  Hypothesis Hcount : counted.

  Lemma counted_step p σ κ ρ :
    step (Λ := L) ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ cost q < cost p.
  Proof.
    intros [e1 σ1 e2 σ2 forks prefix suffix He -> Hstep].
    destruct (Hcount _ _ _ _ _ _ Hstep) as [-> [-> Hlt]].
    destruct prefix as [|a prefix]; simpl in He.
    - injection He as -> <- <-. by exists e2, σ2.
    - injection He as _ Hcontra _. by destruct prefix.
  Qed.

  Theorem counted_prefix n p σ κ ρ :
    steps n ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ n + cost q <= cost p.
  Proof.
    remember ([p],σ) as start. intros Hsteps. revert p σ Heqstart.
    induction Hsteps as [start|n start middle stop obs obs' Hstep _ IH]; intros p σ ->.
    - by exists p, σ.
    - apply counted_step in Hstep as (q & τ & -> & -> & Hsmaller).
      destruct (IH q τ eq_refl) as (r & υ & -> & -> & Hbound).
      exists r, υ. split; first done. split; first done. simpl. lia.
  Qed.

  Lemma counted_suffix p σ φ :
    adequate (Λ := L) NotStuck p σ φ ->
    ∀ budget q τ, cost q <= budget -> run ([p],σ) ([q],τ) ->
    ∃ k v υ, k <= cost q ∧ steps k ([q],τ) [] ([of_val v],υ) ∧ φ v υ.
  Proof.
    intros Hsafe. induction budget using lt_wf_ind; intros q τ Hbudget Hrun.
    have Hnext := adequate_not_stuck _ _ _ _ Hsafe _ _ q eq_refl Hrun (ltac:(by left)).
    destruct Hnext as [[v Hval]|(obs & r & υ & forks & Hstep)].
    { apply of_to_val in Hval as <-.
      exists 0, v, τ. split; first lia. split; first constructor.
      exact (adequate_result _ _ _ _ Hsafe [] _ v Hrun). }
    destruct (Hcount _ _ _ _ _ _ Hstep) as [-> [-> Hsmaller]].
    have Hone : step (Λ := L) ([q],τ) [] ([r],υ).
    { eapply (step_atomic (Λ := L) _ _ _ _ [] [] []); done. }
    destruct (H (cost r) (ltac:(lia)) r υ (le_n _) (rtc_r _ _ _ Hrun (ex_intro _ [] Hone)))
      as (k & v & final & Hbound & Hsteps & Hφ).
    exists (S k), v, final. split; first lia. split; last done.
    exact (nsteps_l _ _ _ _ [] [] Hone Hsteps).
  Qed.

  Theorem counted_completion p σ φ n κ ρ :
    adequate (Λ := L) NotStuck p σ φ ->
    steps n ([p],σ) κ ρ ->
    ∃ k v υ, n + k <= cost p ∧ steps k ρ [] ([of_val v],υ) ∧ φ v υ.
  Proof.
    intros Hsafe Hsteps.
    destruct (counted_prefix _ _ _ _ _ Hsteps) as (q & τ & -> & -> & Hbound).
    have Hrun : run ([p],σ) ([q],τ) by apply erased_steps_nsteps; by exists n, [].
    destruct (counted_suffix _ _ _ Hsafe (cost q) q τ (le_n _) Hrun)
      as (k & v & υ & Hk & Hrest & Hφ).
    exists k, v, υ. split; [lia|done].
  Qed.
End Budget.
