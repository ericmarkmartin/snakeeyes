From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loop.

(* A loop can be specified by the resource at its head. The step may
   return at once, or establish that resource for the next iteration
   under one later. A concrete implementation must pay for that later
   with progress on the back edge. *)
Section Guarded.
  Context {Σ : gFunctors} {A R : Type}.
  Variable step : binding Σ A (A + R).
  Implicit Types (I : A -> iProp Σ) (Φ : R -> iProp Σ).

  Definition iteration I Φ a :=
    run step a (λ branch, match branch with
      | inl b => ▷ I b
      | inr r => Φ r
      end)%I.

  Definition guarded : binding Σ A R.
  Proof.
    refine {| run := λ a Φ, (∃ I : A -> iProp Σ, I a ∗
      □ ∀ x, I x -∗ iteration I Φ x)%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (I) "[HI #Hstep]".
    iExists (λ x, I x ∗ (∀ r, Φ r -∗ Ψ r))%I.
    iSplitL; first by iFrame.
    iIntros "!>" (x) "[HI Hk]". iApply (run_wand with "(Hstep HI)").
    iIntros ([next|r]) "H".
    - iNext. by iFrame.
    - by iApply "Hk".
  Defined.

  Lemma expose a Φ :
    run guarded a Φ -∗ iteration (λ x, run guarded x Φ) Φ a.
  Proof.
    iIntros "H". iDestruct "H" as (I) "[HI #Hstep]".
    iApply (run_wand with "(Hstep HI)"). iIntros ([next|r]) "H"; last done.
    iNext. iExists I. by iFrame.
  Qed.

  Theorem fold : ⊢ unfolds_loop step guarded.
  Proof.
    iIntros "!>" (a Φ) "H".
    iExists (iteration (λ x, run guarded x Φ) Φ). iSplitL; first done.
    iIntros "!>" (x) "H". iApply (run_wand with "H").
    iIntros ([next|r]) "H"; last done. iNext. by iApply expose.
  Qed.

  Lemma unfold a Φ :
    run guarded a Φ ⊣⊢ iteration (λ x, run guarded x Φ) Φ a.
  Proof. iSplit; first iApply expose. iPoseProof fold as "#H". by iApply "H". Qed.

  Theorem simulate body :
    unfolds_loop step body -∗ □ ∀ a Φ, run guarded a Φ -∗ run body a Φ.
  Proof.
    iIntros "#Hbody !>" (a Φ) "H". iLöb as "IH" forall (a).
    iApply "Hbody". iPoseProof (expose a Φ with "H") as "H".
    iApply (run_wand with "H"). iIntros ([next|r]) "H"; last done.
    iNext. by iApply "IH".
  Qed.
End Guarded.
