From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Palladium Require Import Lockstep SequentialWP SequentialRuns
  SequentialFollow FollowBinding Phases PhaseWP PhaseRuns.

(* A single primitive step can change the world and the indicator.
   It can be nondeterministic or stuck. Its WP requires a successor
   and covers every allowed successor. *)
Section Primitive.
  Context {State A : Type}.
  Variable op : State -> A -> State -> Prop.

  Definition primitive_step (p : option A) (σ : State) (q : option A) (τ : State) :=
    p = None ∧ ∃ v, op σ v τ ∧ q = Some v.

  Lemma primitive_laws : LanguageMixin Some id (quiet primitive_step).
  Proof.
    constructor; first done.
    - intros p v H. by symmetry.
    - by intros p σ κ q τ forks (_ & _ & -> & _).
  Qed.

  Definition primitive_machine := Sequential Some id primitive_step primitive_laws.
  Definition primitive_job := Job primitive_machine None.

  Lemma primitive_run σ a τ :
    job_finishes primitive_job σ a τ <-> op σ a τ.
  Proof.
    split.
    - intros [[|n] H]; first by inversion H.
      apply completes_more in H as (q & u & (_ & v & Hop & ->) & Hlast).
      by apply (completes_value primitive_machine) in Hlast as (_ & -> & ->).
    - intros Hop. exists 1. apply completes_more. exists (Some a),τ. split; last constructor.
      split; first done. by exists a.
  Qed.

  Context {Code B : Type}.
  Variable inner : sequential Code B State.
  Variable start : A -> Code.
  Local Notation next := (λ a, @inr B Code (start a)).
  Local Notation result := (λ _ : A, @id B).
  Definition with_setup :=
    Job (follow_sequence primitive_machine inner next result)
      (use_first primitive_machine inner next result None).

  Lemma setup_run σ b τ :
    job_finishes with_setup σ b τ <->
      ∃ a u l, op σ a u ∧ completes_in inner l (start a) u b τ.
  Proof.
    split.
    - intros [n Hrun].
      apply follow_cost in Hrun as (a & u & k & l & _ & Hfirst & v & Hlast & <-).
      exists a,u,l. split; last done. apply primitive_run. by exists k.
    - intros (a & u & l & Hop & Hlast).
      apply primitive_run in Hop as [k Hfirst]. exists (k + l).
      apply follow_cost. exists a,u,k,l. repeat split; try done. by exists b.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.
  Local Notation token := (ghost_var δ (1/2) (A:=State)).

  Lemma wp_primitive σ Φ :
    (∃ v τ, op σ v τ) ->
    token σ -∗ (∀ v τ, ⌜op σ v τ⌝ -∗ token τ ==∗ Φ v) -∗
    job_wp δ primitive_job Φ.
  Proof.
    iIntros ([v [τ Hrun]]) "Ht Hk".
    iApply (sequential_lift primitive_machine δ None σ Φ with "Ht").
    { exists (Some v),τ. split; first done. by exists v. }
    iIntros (q u [_ [a [H ->]]]) "Ht".
    iMod ("Hk" with "[] Ht") as "H"; first done.
    iModIntro. by iApply (sequential_done primitive_machine δ).
  Qed.

  Lemma wp_setup σ Φ :
    (∃ a u, op σ a u) ->
    token σ -∗
    (∀ a u, ⌜op σ a u⌝ -∗ token u ==∗ sequential_wp inner δ (start a) Φ) -∗
    job_wp δ with_setup Φ.
  Proof.
    iIntros (Hex) "Ht Hk".
    iApply (wp_follow primitive_machine inner next result δ None Φ).
    by iApply (wp_primitive _ _ Hex with "Ht").
  Qed.
End Primitive.
