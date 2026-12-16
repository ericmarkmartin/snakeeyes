From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager.
From SnakeEyes.Palladium Require Import SequentialWP Phases PhaseWP AfterSuppression.

Section Proof.
  Context {W Slot A E State : Type} `{Countable Id, !invGS Σ, !ghost_varG Σ State}.
  Local Notation result := (api_result (completion A) E).
  Variable δ : gname.
  Variable model : context_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable carry : A -> iProp Σ.
  Variable left_body right_body : Id -> effect W A E.
  Variable left right : Id -> sequential_job State result.
  Variable x y : Id.
  Local Notation trace := (suppression_trace
    (with_context model left_body x) (with_context model right_body y)).

  Definition two_blocks_post w (r : bool * result) :=
    (∃ u, ⌜trace w r u⌝ ∗ completion_resources carry r.2 ∗ runtime u (pending r.2) ∗
      if r.1 then emp else hold y)%I.

  (* The caller supplies the two evaluated roots in advance. They
     may alias. If the first block already returns or raises, the
     reserved input to the second is returned to the caller. *)
  Theorem wp_two_blocks w :
    context_spec model runtime hold left_body carry (job_binding δ left) -∗
    context_spec model runtime hold right_body carry (job_binding δ right) -∗
    hold x -∗ hold y -∗ runtime w None -∗
    job_wp δ (after_suppression (left x) (right y)) (two_blocks_post w).
  Proof.
    iIntros "#Hleft #Hright Hx Hy Hw".
    iApply wp_after_suppression.
    iPoseProof ("Hleft" $! x w with "Hx Hw") as "Hfirst".
    iApply (sequential_wand with "Hfirst").
    iIntros (result1) "H". iDestruct "H" as (mid Hrun) "[Hcarry Hw]".
    destruct result1 as [[a|]|e].
    - iExists mid. iFrame. iPureIntro. split; [discriminate|done].
    - iPoseProof ("Hright" $! y mid with "Hy Hw") as "Hsecond".
      iApply (sequential_wand with "Hsecond").
      iIntros (r) "H". iDestruct "H" as (u Hnext) "[Hcarry' Hw]".
      iExists u. iFrame. iPureIntro. by exists mid.
    - iExists mid. iFrame. iPureIntro. split; [discriminate|done].
  Qed.
End Proof.
