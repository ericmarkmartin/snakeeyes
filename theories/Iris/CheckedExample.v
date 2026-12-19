From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph EvalScene
  CacheProgram ExtendedScene ExtendedTrace CheckedTrace.
From SnakeEyes.Iris Require Import Ownership Collection CountedGraph CountedTransition
  RegisteredRequired ExtendedInputs ExtendedExample CheckedProgram.

Lemma memory_live : ready pool diagnose.
Proof. intros s. apply check_live_exact. by vm_compute. Qed.

Definition roots k := occurrences (input k).

Lemma allocation_counts :
  multiplicity memory_error (roots NoStorage) = 0 ∧
  multiplicity memory_error (with_indicator (roots NoStorage) (Some memory_error)) = 1 ∧
  multiplicity value (roots NoStorage) = 5.
Proof. by vm_compute. Qed.

Section Graph.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.

  Definition retained k := kept pool (input k) (outcome k) (final k).
  Definition balanced k :=
    released ExtendedScene.services pool (input k) (outcome k) (final k).

  Theorem run k : ⊢ |==> retained k.
  Proof.
    exact (retain ExtendedScene.services pool diagnose (input k) (initial k) _ _
      closed_pool (live_inputs k) safe memory_live (CheckedTrace.schedule k)).
  Qed.

  Theorem discharge k : ⊢ |==> balanced k.
  Proof.
    iMod (run k) as "H". by iApply (CheckedProgram.close ExtendedScene.services pool with "H").
  Qed.

  (* Expose the indicator's occurrence independently of the
     caller loans. A returned null contributes no ordinary occurrence. *)
  Theorem failed k e :
    outcome k = Raised e ->
    ⊢ |==> ∃ γ η,group_facts γ (records pool) ∗
      resources (root γ) (input k) ∗
      CountedTransition.counted γ pool η (final k) (roots k) (Some e).
  Proof.
    iIntros (Herror). iMod (discharge k) as "H".
    iEval (rewrite /balanced Herror) in "H". done.
  Qed.

  Theorem allocation :
    ⊢ |==> ∃ γ η,group_facts γ (records pool) ∗
      resources (root γ) (input NoStorage) ∗
      object_store γ pool (with_indicator (roots NoStorage) (Some memory_error)) ∗
      ghost_var η 1 (final NoStorage,Some memory_error) ∗ root γ memory_error.
  Proof. exact (failed NoStorage memory_error eq_refl). Qed.
End Graph.
