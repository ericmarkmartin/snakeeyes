From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language.

(* Counts completed machine instructions. The time a runtime spends
   inside a callback or a length operation is outside this measure. *)
Fixpoint depth {F} (c : code F) : nat :=
  match c with
  | Copy _ k | Call _ _ k | BindLength _ k | BindItem _ _ k => S (depth k)
  | IfZero _ yes no => S (Nat.max (depth yes) (depth no))
  | TryCall _ _ yes no => S (Nat.max (depth yes) (S (depth no)))
  | ReturnLength _ | ReturnConstant _ | ReturnScalar _ | RaiseLocal _ => 1
  end.

Definition remaining {Id F} (p : process Id F) : nat :=
  match p with
  | InFrame _ _ c => depth c
  | Finished _ => 0
  | Catching _ _ _ no => S (depth no)
  end.

Section Bounds.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation L := (palladium m).
  Local Notation steps := (nsteps (Λ := L)).
  Local Notation run := (rtc (erased_step (Λ := L))).

  Lemma transition_decreases p σ q τ :
    transition m p σ q τ -> remaining q < remaining p.
  Proof.
    intros H. destruct H; simpl; try lia.
    - destruct r; simpl; lia.
    - destruct r; simpl; lia.
    - unfold branch. destruct (decide _); simpl; lia.
    - destruct r; simpl; lia.
    - destruct r; simpl; lia.
  Qed.

  Lemma one_instruction p σ κ ρ :
    step (Λ := L) ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ transition m p σ q τ.
  Proof.
    intros [e1 σ1 e2 σ2 forks prefix suffix He -> (-> & -> & Hstep)].
    destruct prefix as [|a prefix]; simpl in He.
    - injection He as -> <- <-. by exists e2, σ2.
    - injection He as _ Hcontra _. by destruct prefix.
  Qed.

  Theorem prefix_bound n p σ κ ρ :
    steps n ([p],σ) κ ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ κ = [] ∧ n + remaining q <= remaining p.
  Proof.
    remember ([p],σ) as start. intros Hsteps. revert p σ Heqstart.
    induction Hsteps as [start|n start middle stop obs obs' Hstep _ IH]; intros p σ ->.
    - by exists p, σ.
    - apply one_instruction in Hstep as (q & τ & -> & -> & Hstep).
      destruct (IH q τ eq_refl) as (r & υ & -> & -> & Hbound).
      exists r, υ. pose proof (transition_decreases _ _ _ _ Hstep).
      split; first done. split; first done. simpl. lia.
  Qed.

  Lemma safe_suffix p σ φ :
    adequate (Λ := L) NotStuck p σ φ ->
    ∀ budget q τ, remaining q <= budget -> run ([p],σ) ([q],τ) ->
    ∃ k v υ, k <= remaining q ∧ steps k ([q],τ) [] ([Finished v],υ) ∧ φ v υ.
  Proof.
    intros Hsafe. induction budget as [|budget IH]; intros q τ Hbudget Hrun.
    - destruct q as [xs zs body|out|xs zs e no]; last by simpl in Hbudget; lia.
      + destruct body; simpl in Hbudget; lia.
      + exists 0, out, τ. split; first done. split; first constructor.
        exact (adequate_result _ _ _ _ Hsafe [] _ out Hrun).
    - have Hnext := adequate_not_stuck _ _ _ _ Hsafe _ _ q eq_refl Hrun (ltac:(by left)).
      destruct Hnext as [[v Hval]|Hnext].
      { destruct q as [xs zs body|out|xs zs e no]; try discriminate.
        exists 0, out, τ. split; first done. split; first constructor.
        exact (adequate_result _ _ _ _ Hsafe [] _ out Hrun). }
      apply reducible_iff in Hnext as (r & υ & Hstep).
      have Hsmaller := transition_decreases _ _ _ _ Hstep.
      have Hone : step (Λ := L) ([q],τ) [] ([r],υ).
      { eapply (step_atomic (Λ := L) _ _ _ _ [] [] []); done. }
      destruct (IH r υ (ltac:(lia)) (rtc_r _ _ _ Hrun (ex_intro _ [] Hone)))
        as (k & v & final & Hbound & Hsteps & Hφ).
      exists (S k), v, final. split; first lia. split; last done.
      exact (nsteps_l _ _ _ _ [] [] Hone Hsteps).
  Qed.

  (* Every prefix extends to a permitted result within the original
     budget, even for a relation with many possible successors. *)
  Theorem complete_prefix p σ φ n κ ρ :
    adequate (Λ := L) NotStuck p σ φ ->
    steps n ([p],σ) κ ρ ->
    ∃ k v υ, n + k <= remaining p ∧ steps k ρ [] ([Finished v],υ) ∧ φ v υ.
  Proof.
    intros Hsafe Hsteps.
    destruct (prefix_bound _ _ _ _ _ Hsteps) as (q & τ & -> & -> & Hbound).
    have Hrun : run ([p],σ) ([q],τ) by apply erased_steps_nsteps; by exists n, [].
    destruct (safe_suffix _ _ _ Hsafe (remaining q) q τ (le_n _) Hrun)
      as (k & v & υ & Hk & Hrest & Hφ).
    exists k, v, υ. split; [lia|done].
  Qed.

  Corollary safe_completion p σ φ :
    adequate (Λ := L) NotStuck p σ φ ->
    ∃ k v υ, k <= remaining p ∧ steps k ([p],σ) [] ([Finished v],υ) ∧ φ v υ.
  Proof.
    intros Hsafe. apply (safe_suffix p σ φ Hsafe (remaining p)); done.
  Qed.
End Bounds.
