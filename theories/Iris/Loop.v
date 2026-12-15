From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.

Section Loop.
  Context {Σ : gFunctors} {A R : Type}.
  Variable step : binding Σ A (A + R).

  (* The binding supplies one guarded unfold, including any physical
     control-flow step needed for a back edge. A return can be immediate. *)
  Definition unfolds_loop (body : binding Σ A R) : iProp Σ :=
    (□ ∀ a Φ, run step a (λ branch,
       match branch with
       | inl b => ▷ run body b Φ
       | inr r => Φ r
       end) -∗ run body a Φ)%I.

  Context {W : Type}.
  Variable pre : A -> W -> iProp Σ.
  Variable post : A -> W -> R -> iProp Σ.

  (* Each continuation carries its own world and a linear proof that
     closing the tail also closes the original call. This can return
     resources, extend an inductive trace or supply both. *)
  Definition loop_step : iProp Σ :=
    (□ ∀ a w, pre a w -∗ run step a (λ branch,
       match branch with
       | inl b => ∃ mid, pre b mid ∗ (∀ r, post b mid r -∗ post a w r)
       | inr r => post a w r
       end))%I.

  Lemma implement_loop body :
    unfolds_loop body -∗ loop_step -∗
    □ ∀ a w, pre a w -∗ run body a (post a w).
  Proof.
    iIntros "#Hunfold #Hstep !>" (a w) "Hpre".
    iLöb as "IH" forall (a w).
    iApply "Hunfold". iApply (run_wand with "(Hstep Hpre)").
    iIntros ([b|r]) "H"; last done.
    iDestruct "H" as (mid) "[Hpre Hreturn]". iNext.
    by iApply (run_wand with "(IH Hpre) Hreturn").
  Qed.
End Loop.
