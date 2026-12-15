From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop.
From SnakeEyes.Iris Require Import Contract Effects Loop EffectLoop BoundedLoop Realization.

(* Finite execution of EffectLoop when the initial world supplies a
   bound. The interface of the resulting binding has no fuel argument. *)
Section BoundedEffect.
  Context `{Σ : gFunctors} {W I C A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable keep : I -> iProp Σ.
  Variable valid : I -> W -> Prop.
  Variable initial : I -> W -> C.
  Variable action : I -> C -> effect W (C + A) E.
  Variable rank : I * C -> W -> nat.
  Local Notation state := (I * C)%type.
  Local Notation active i := (reached (action i) (initial i) (valid i)).
  Local Notation result := (api_result A E).
  Local Notation decision := (api_result (C + A) E).
  Local Notation pre := (loop_input runtime keep valid initial action).
  Local Notation post := (loop_output runtime keep action).
  Variables (begin : binding Σ I (C * nat)) (step : binding Σ state decision)
    (fallback : binding Σ state result).
  Local Notation body n := (unroll (iteration step) fallback n).

  Definition ranked : Prop := forall i c w next mid,
    active i c w -> action i c w (Returned (inl next)) mid ->
    decreases rank (i,c) w (i,next) mid.

  Definition budget : iProp Σ :=
    (□ ∀ i w, ⌜valid i w⌝ -∗ keep i -∗ runtime w None -∗
      run begin i (λ r, ⌜r.1 = initial i w /\ (rank (i,r.1) w < r.2)%nat⌝ ∗
                         keep i ∗ runtime w None))%I.

  Lemma ranked_step :
    ranked -> step_spec runtime keep valid initial action step -∗
    step_rule (iteration step) pre post (decreases rank).
  Proof.
    iIntros (Hrank) "#Hstep !>". iIntros ([i c] w) "(%Hactive & Hkeep & Hw)".
    iPoseProof ("Hstep" $! i c w with "[//] Hkeep Hw") as "H".
    iApply (run_wand step with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hstep) "[Hkeep Hw]". destruct out as [[next|answer]|e].
    - iExists mid. iSplit; first by iPureIntro; eapply Hrank; eassumption.
      iSplitL "Hkeep Hw".
      + rewrite /loop_input /=. iFrame. iPureIntro. eapply Continuing; eassumption.
      + iIntros (out) "H". iDestruct "H" as (after Htail) "[Hkeep Hw]".
        iExists after. iFrame. iPureIntro. eapply Advance; eassumption.
    - iExists mid. iFrame. iPureIntro. by apply Finish.
    - iExists mid. iFrame. iPureIntro. by apply Fail.
  Qed.

  Definition counted : binding Σ I result.
  Proof.
    refine {| run := λ i Φ, run begin i (λ r, run (body r.2) (i,r.1) Φ) |}.
    iIntros (i Φ Ψ) "H Hk". iApply (run_wand begin with "H").
    iIntros (r) "H". by iApply (run_wand (body r.2) with "H Hk").
  Defined.

  Lemma implement_counted :
    ranked -> budget -∗ step_spec runtime keep valid initial action step -∗
    iteration_spec runtime keep valid initial action counted.
  Proof.
    iIntros (Hrank) "#Hbegin #Hstep !>". iIntros (i w Hvalid) "Hkeep Hw".
    iPoseProof (ranked_step Hrank with "Hstep") as "#Hrule".
    iApply (run_wand begin with "(Hbegin [//] Hkeep Hw)").
    iIntros ([c n]) "(%Hpair & Hkeep & Hw)".
    destruct Hpair as [Hc Hn]. simpl in Hc, Hn. subst c.
    iPoseProof (bounded_loop (iteration step) pre post fallback rank n with "Hrule") as "#Hbody".
    iApply ("Hbody" $! (i,initial i w) w with "[//] [Hkeep Hw]").
    rewrite /loop_input /=. iFrame. iPureIntro. by apply Beginning.
  Qed.

  Lemma realize_iteration :
    realizable step -> realizable (iteration step).
  Proof.
    iIntros (Hstep a Φ) "H". iMod (Hstep a _ with "H") as ([[c|answer]|e]) "H".
    - by iExists (inl (a.1,c)).
    - by iExists (inr (Returned answer)).
    - by iExists (inr (Raised e)).
  Qed.

  Lemma realize_counted :
    realizable begin -> realizable step -> realizable fallback -> realizable counted.
  Proof.
    iIntros (Hbegin Hstep Hfallback i Φ) "H". iMod (Hbegin i _ with "H") as ([c n]) "H".
    by iApply (realize_unroll _ _ _ (realize_iteration Hstep) Hfallback (i,c)).
  Qed.
End BoundedEffect.
