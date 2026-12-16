From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing VectorCall
  VectorCases StackScene.
From SnakeEyes.Iris Require Import Contract Ownership RootList OperatorPhase Tracing Collection
  GraphEdit GraphBootstrap GraphPins VectorArguments VectorCases AreaLedger.

Section State.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Existing Instance objects_rootsG.
  Variable γ : object_names.
  Variable η χ : gname.

  Definition extra w err : iProp Σ :=
    (group_facts γ (records (pool w)) ∗ ghost_var η 1 (w,err) ∗
      accepted_ref (root γ) err ∗ ledger χ (areas w))%I.
  Definition state := vector_runtime γ (heap_of model) extra.

  Lemma split_state w err :
    state w err ⊣⊢ edit_state γ pool η w err ∗ ledger χ (areas w).
  Proof.
    iSplit.
    - iDestruct 1 as (rs) "(Hs & Hr & Hv & He & $)". iExists rs. by iFrame.
    - iIntros "[H Hl]". iDestruct "H" as (rs) "([Hs Hr] & Hv & He)". iExists rs. by iFrame.
  Qed.

  Lemma retained w e :
    state w (Some e) -∗ ⌜live (pool w) e⌝.
  Proof.
    rewrite split_state. iIntros "[Hs _]". iApply (edit_pending γ pool η w (Some e) with "Hs").
  Qed.

  Lemma balanced_areas w err n :
    areas w = ∅ -> state w err -∗ lease χ n -∗ False.
  Proof.
    intros Hempty. rewrite split_state Hempty. iIntros "[_ Hl] Hn".
    by iApply (no_lease with "Hl Hn").
  Qed.
End State.

Local Existing Instance objects_rootsG.
Lemma initialize `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)} m xs :
  Forall (live (pool (start m))) xs ->
  ⊢ |==> ∃ γ η χ, state γ η χ (start m) None ∗ list_roots γ xs.
Proof.
  iIntros (Hlive).
  iMod (bootstrap_graph (vm_graph false) ∅ (vm_closed false)) as (γ) "(Hs & _ & _)".
  { intros x. by rewrite gmultiset_elem_of_empty. }
  iMod (pin γ _ _ _ Hlive with "Hs") as "[Hs Hl]".
  iMod (ghost_var_alloc (start m,@None nat)) as (η) "Hv".
  iMod empty_ledger as (χ) "Hareas".
  iModIntro. iExists γ, η, χ. iFrame "Hl". rewrite split_state. iFrame "Hareas".
  iExists _. by iFrame.
Qed.
