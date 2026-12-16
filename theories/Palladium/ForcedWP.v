From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Palladium Require Import Lockstep SequentialWP SequentialRuns ForcedSteps.

Section Runs.
  Context {T V S : Type}.
  Variable m : sequential T V S.
  Local Notation step := (advance m).
  Context `{!invGS Σ, !ghost_varG Σ S}.
  Variable δ : gname.
  Local Notation token := (ghost_var δ (1/2) (A:=S)).
  Local Notation wp := (sequential_wp m δ).

  Lemma wp_forced n p σ q τ Φ :
    forced m n p σ q τ ->
    token σ -∗ (token τ -∗ wp q Φ) -∗ wp p Φ.
  Proof.
    intros Htrace. induction Htrace as [pc σ|k pc σ next υ q τ Hstep _ IH].
    - by iIntros "Ht H"; iApply "H".
    - iIntros "Ht H". iApply (sequential_lift m δ pc σ with "Ht").
      { exists next,υ. by apply Hstep. }
      iIntros (r u Hmove) "Ht". apply Hstep in Hmove as [-> ->].
      iModIntro. by iApply (IH with "Ht H").
  Qed.

  (* A forced self-loop is safe for partial correctness and can
     never contribute a completing run or a return value. *)
  Lemma wp_self_loop p σ Φ :
    unique_step step p σ p σ -> token σ -∗ wp p Φ.
  Proof.
    intros Hloop. iIntros "Ht". iLöb as "IH".
    iApply (sequential_lift_later m δ p σ with "Ht").
    { exists p,σ. by apply Hloop. }
    iNext. iIntros (q τ Hstep) "Ht". apply Hloop in Hstep as [-> ->].
    iModIntro. by iApply "IH".
  Qed.

  Lemma self_loop_diverges p σ n v τ :
    unique_step step p σ p σ -> ¬ completes_in m n p σ v τ.
  Proof.
    intros Hloop. induction n as [|n IH].
    - inversion 1; subst. eapply forced_not_final. by apply Hloop.
    - intros (q & u & Hstep & Hrun)%completes_more.
      by apply Hloop in Hstep as [-> ->].
  Qed.

  (* A failing allocation loops. Success may select any one of
     several entries, each with its own state and matching final
     state. The relation records which choices really exist. *)
  Record choice_prefix p σ fail (entries : T -> S -> S -> Prop) n v := ChoicePrefix {
    initials : ∀ q u, step p σ q u <-> (q = fail ∧ u = σ) ∨ ∃ τ, entries q u τ;
    stalled : unique_step step fail σ fail σ;
    continuation_trace : ∀ q u τ, entries q u τ -> forced m n q u (result_term m v) τ
  }.

  Lemma choice_exact p σ fail entries n v k r τ :
    choice_prefix p σ fail entries n v ->
    (completes_in m k p σ r τ <-> k = Datatypes.S n ∧ r = v ∧ ∃ q u, entries q u τ).
  Proof.
    intros [Hstep Hfail Hrun]. destruct k as [|k].
    - split; last by intros [H _]; discriminate. inversion 1; subst.
      exfalso. eapply forced_not_final. apply Hstep. by left.
    - rewrite completes_more. split.
      + intros (q & y & Hnext & Htail). apply Hstep in Hnext as [[-> ->]|[u Hentry]].
        * exfalso. by eapply (self_loop_diverges _ _ _ _ _ Hfail).
        * apply (forced_exact _ _ _ _ _ _ _ _ _ (Hrun q y u Hentry)) in Htail as (-> & -> & ->).
          split; first done. split; first done. by exists q,y.
      + intros ([= ->] & -> & q & y & Hentry). exists q,y.
        split; last by apply forced_run, Hrun. apply Hstep. right. by exists τ.
  Qed.

  Theorem wp_choice p σ fail entries n v Φ :
    choice_prefix p σ fail entries n v ->
    token σ -∗ (∀ q u τ, ⌜entries q u τ⌝ -∗ token τ -∗ Φ v) -∗ wp p Φ.
  Proof.
    intros [Hstep Hfail Hrun]. iIntros "Ht H".
    iApply (sequential_lift m δ p σ with "Ht").
    { exists fail,σ. apply Hstep. by left. }
    iIntros (q u Hnext) "Ht". iModIntro. apply Hstep in Hnext as [[-> ->]|[τ Hentry]].
    - by iApply (wp_self_loop _ _ _ Hfail with "Ht").
    - iApply (wp_forced _ _ _ _ _ _ (Hrun q u τ Hentry) with "Ht").
      iIntros "Ht". iApply sequential_done. by iApply ("H" with "[//] Ht").
  Qed.

  (* Allocation can branch into a forced loop or enter code with a
     known deterministic prefix. The loop contributes to safety,
     but never to the set of finite results. *)
  Record branching_prefix p σ fail entered n v τ := BranchingPrefix {
    branches : ∀ q u, step p σ q u <-> (q = fail ∨ q = entered) ∧ u = σ;
    failure_loops : unique_step step fail σ fail σ;
    success_trace : forced m n entered σ (result_term m v) τ
  }.

  Lemma unique_entry p σ fail entered n v τ :
    branching_prefix p σ fail entered n v τ ->
    choice_prefix p σ fail (λ q u t,q = entered ∧ u = σ ∧ t = τ) n v.
  Proof.
    intros [Hstep Hfail Hrun]. constructor; try done.
    - intros q u. rewrite Hstep. naive_solver.
    - by intros q u t (-> & -> & ->).
  Qed.

  Theorem branching_exact p σ fail entered n v τ k r u :
    branching_prefix p σ fail entered n v τ ->
    (completes_in m k p σ r u <-> k = Datatypes.S n ∧ r = v ∧ u = τ).
  Proof.
    intros H. rewrite (choice_exact _ _ _ _ _ _ _ _ _ (unique_entry _ _ _ _ _ _ _ H)).
    naive_solver.
  Qed.

  Theorem wp_branching p σ fail entered n v τ Φ :
    branching_prefix p σ fail entered n v τ ->
    token σ -∗ (token τ -∗ Φ v) -∗ wp p Φ.
  Proof.
    iIntros (Hprefix) "Ht H".
    iApply (wp_choice _ _ _ _ _ _ Φ (unique_entry _ _ _ _ _ _ _ Hprefix) with "Ht").
    iIntros (q u t [_ [_ ->]]) "Ht". by iApply "H".
  Qed.
End Runs.
