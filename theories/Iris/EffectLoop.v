From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop.
From SnakeEyes.Iris Require Import Contract Effects Loop.

(* An operation keeps the same arguments and their linear resources
   across every iteration, while the cursor and world may both change. *)
Section Iterate.
  Context {Σ : gFunctors} {W I C A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable keep : I -> iProp Σ.
  Variable valid : I -> W -> Prop.
  Variable initial : I -> W -> C.
  Variable action : I -> C -> effect W (C + A) E.
  Local Notation active i := (reached (action i) (initial i) (valid i)).
  Local Notation state := (I * C)%type.
  Local Notation result := (api_result A E).
  Local Notation decision := (api_result (C + A) E).
  Local Notation one := (binding Σ state decision).

  Definition start_spec (start : binding Σ I C) : iProp Σ :=
    (□ ∀ i w, ⌜valid i w⌝ -∗ keep i -∗ runtime w None -∗
      run start i (λ c, ⌜c = initial i w⌝ ∗ keep i ∗ runtime w None))%I.

  Definition step_spec (entry : one) : iProp Σ :=
    (□ ∀ i c w, ⌜active i c w⌝ -∗ keep i -∗ runtime w None -∗
      run_effect runtime entry (i,c) (action i c) w (λ _ _, keep i))%I.

  Definition iteration (entry : one) : binding Σ state (state + result).
  Proof.
    refine {| run := λ a Φ, run entry a (λ out, match out with
    | Returned (inl c) => Φ (inl (a.1,c))
    | Returned (inr answer) => Φ (inr (Returned answer))
    | Raised e => Φ (inr (Raised e))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([[c|answer]|e]) "H"; by iApply "Hk".
  Defined.

  Definition loop_input (a : state) w : iProp Σ :=
    (⌜active a.1 a.2 w⌝ ∗ keep a.1 ∗ runtime w None)%I.
  Definition loop_output (a : state) w (out : result) : iProp Σ :=
    (∃ after, ⌜iterate (action a.1) a.2 w out after⌝ ∗ keep a.1 ∗ runtime after (pending out))%I.

  Lemma step_correct entry :
    step_spec entry -∗ loop_step (iteration entry) loop_input loop_output.
  Proof.
    iIntros "#Hentry !>" ([i c] w) "(%Hactive & Hkeep & Hw)".
    iPoseProof ("Hentry" $! i c w with "[//] Hkeep Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hstep) "[Hkeep Hw]". destruct out as [[next|answer]|e].
    - iExists mid. iSplitL "Hkeep Hw".
      + rewrite /loop_input /=. iFrame. iPureIntro. eapply Continuing; eassumption.
      + iIntros (out) "H". iDestruct "H" as (after Htail) "[Hkeep Hw]".
        iExists after. iFrame. iPureIntro. eapply Advance; eassumption.
    - iExists mid. iFrame. iPureIntro. by apply Finish.
    - iExists mid. iFrame. iPureIntro. by apply Fail.
  Qed.

  Definition initialized (start : binding Σ I C) (body : binding Σ state result)
      : binding Σ I result.
  Proof.
    refine {| run := λ i Φ, run start i (λ c, run body (i,c) Φ) |}.
    iIntros (i Φ Ψ) "H Hk". iApply (run_wand start with "H"). iIntros (c) "H".
    by iApply (run_wand body with "H Hk").
  Defined.

  Definition iteration_spec (entry : binding Σ I result) : iProp Σ :=
    (□ ∀ i w, ⌜valid i w⌝ -∗ keep i -∗ runtime w None -∗
      run_effect runtime entry i (run_from (action i) (initial i)) w (λ _ _, keep i))%I.

  Lemma implement_iteration start entry body :
    start_spec start -∗ step_spec entry -∗ unfolds_loop (iteration entry) body -∗
    iteration_spec (initialized start body).
  Proof.
    iIntros "#Hstart #Hentry #Hloop !>" (i w Hvalid) "Hkeep Hw".
    iPoseProof (step_correct entry with "Hentry") as "#Hstep".
    iPoseProof (implement_loop _ _ _ _ with "Hloop Hstep") as "#Hbody".
    iApply (run_wand start with "(Hstart [//] Hkeep Hw)"). iIntros (c) "(-> & Hkeep & Hw)".
    iApply ("Hbody" $! (i,initial i w) w). rewrite /loop_input /=. iFrame. iPureIntro. by apply Beginning.
  Qed.
End Iterate.
