From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Tracing.
From SnakeEyes.Iris Require Import Contract Effects Ownership Tracing TracingUpdates
  GraphBootstrap GraphEdit Publication Realization.

Section Scalars.
  Context {Σ : gFunctors} {W O E D : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.

  Lemma execute_scalar (entry : binding Σ O (api_result D E)) action x w out after :
    realizable entry -> effect_at (action x) w out after ->
    unary_spec runtime (logical_handle hold) action entry -∗
    hold x -∗ runtime w None ==∗ hold x ∗ runtime after (pending out).
  Proof.
    iIntros (Hreal Hknown) "#Hapi Hx Hw".
    iPoseProof ("Hapi" $! x x w with "[Hx] Hw") as "H"; first by iFrame.
    iMod (Hreal x _ with "H") as (answer last Hstep) "[[_ Hx] Hw]".
    apply Hknown in Hstep as [-> ->]. by iFrame.
  Qed.
End Scalars.

Section Bootstrap.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable heap : W -> object_heap Id.

  Lemma bootstrap_edit w x :
    heap_closed (heap w) -> live (heap w) x ->
    ⊢ |==> ∃ γ η, root γ x ∗ edit_state γ heap η w None.
  Proof.
    iIntros (Hclosed Hlive). iMod (bootstrap_graph (heap w) ∅ Hclosed)
      as (γ) "(Hs & _ & _)".
    { intros y. by rewrite gmultiset_elem_of_empty. }
    iMod (traced_root γ _ _ x Hlive with "Hs") as "[Hs Hx]".
    iMod (ghost_var_alloc (w,(None : option Id))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hx". iExists _. by iFrame.
  Qed.
End Bootstrap.
