From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram
  ContextEdge ContextActions ContextCases.
From SnakeEyes.Iris Require Import Contract Ownership Collection RootList
  ExtendedCoverage RegisteredContext RegisteredAlias RootRelease BaselineSlot.
From SnakeEyes.Runtime Require Import CauseCases.
Require SnakeEyes.Iris.RegisteredTake SnakeEyes.Iris.CauseActions.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Local Notation rs := (roots caller).
  Local Notation state γ η w := (storage γ η focus current w rs target).
  Local Notation facts γ := (Iris.ContextEdge.remainder γ focus).

  Lemma supported : supports focus target.
  Proof. by left. Qed.

  Lemma step γ η w :
    state γ η w ==∗ state γ η (transfer w).
  Proof.
    iIntros "Hw". iPoseProof (Iris.CauseActions.run_transfer γ η focus old target
      w rs target supported with "Hw") as "H".
    iMod (Iris.CauseActions.realize_transfer γ η focus old target src _ with "H") as (_) "$".
    done.
  Qed.

  (* Both the caller and the indicator retain next during the transfer.
     The getter issues its own occurrence and the setter takes it.
     The displaced exception reenters and clears the new cause. *)
  Theorem transfer_once :
    ⊢ |==> ∃ γ η,list_roots γ caller ∗ facts γ ∗ state γ η result.
  Proof.
    iMod (initialized first caller entry closed live_inputs)
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite /caller !list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Hnext & Htail)".
    iMod (raise_copy γ first η entry rs target with "Hnext Hw") as "[Hnext Hw]".
    iDestruct (Iris.ContextEdge.focus γ focus (current entry) with "Hfacts") as "[Hd Hrest]".
    iMod (step γ η entry with "[Hw Hd]") as "Hw"; first by iSplitL "Hw".
    iEval (rewrite completes) in "Hw". iModIntro. iExists γ,η. iFrame "Hrest Hw".
    by rewrite /caller !list_roots_cons; iFrame.
  Qed.

  Theorem repeat_transfer :
    ⊢ |==> ∃ γ η,list_roots γ caller ∗ facts γ ∗ state γ η twice.
  Proof.
    iMod transfer_once as (γ η) "(Hcaller & Hfacts & Hw)".
    iMod (step with "Hw") as "Hw". iMod (step with "Hw") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  (* Transfer the pending exception back out and release both external
     references to next. It remains reachable through the context even
     though the hook cleared the cause. *)
  Theorem release_both :
    ⊢ |==> ∃ γ η,root γ src ∗ root γ singleton ∗ retired γ old ∗
      observed γ η last survivors None result.
  Proof.
    iMod transfer_once as (γ η) "(Hcaller & Hrest & [Hw Hd])".
    iEval (rewrite /caller !list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Hnext & Hglobal & _)".
    iMod (RegisteredTake.transfer γ last η result rs target with "Hw") as "[Hsaved Hw]".
    iMod (RegisteredAlias.release γ last η result rs None target with "Hw Hsaved") as "Hw".
    have Hrs : rs = register survivors target.
    { rewrite /caller /roots /survivors /roots /target /register !list_to_set_disj_cons.
      multiset_solver. }
    iEval (rewrite Hrs) in "Hw".
    iMod (RegisteredAlias.release γ last η result survivors None target
      with "Hw Hnext") as "Hw".
    iMod (RootRelease.collect γ η last survivors None result with "[Hd Hrest] Hw") as "H".
    { rewrite /last Iris.ContextEdge.focus. by iFrame. }
    iDestruct "H" as "(Hfacts & Hw & #Hdead)".
    iModIntro. iExists γ,η. iFrame "Hsrc Hglobal". iSplitR.
    - destruct context_survives as (_ & _ & _ & Hgone).
      by iApply (retired_member _ _ _ _ Hgone with "Hdead").
    - by iFrame.
  Qed.
End Cases.
