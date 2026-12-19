From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph
  Evaluation VectorArguments EvalScene CacheProgram ExtendedScene ExtendedTrace.
From SnakeEyes.Iris Require Import Ownership ExtendedProgram ExtendedInputs
  RegisteredNullable ExtendedRun.

Local Ltac live_identity := first [done | apply check_live_exact; by vm_compute].

Lemma safe : ExtendedProgram.supported ExtendedScene.services pool.
Proof.
  constructor.
  - intros ds [k active es]. destruct k; live_identity.
  - intros g [k active es]. destruct k; live_identity.
  - intros count [k active es]. destruct k; live_identity.
  - constructor.
    + intros d [k active es]. destruct k; live_identity.
    + intros a s. change (GraphTransition.available pool
        (target (λ _,None) (enter a s).1)).
      rewrite /enter. destruct (bool_decide (NoDup (vector_keys a.1.2))); live_identity.
    + intros a [k active es]. destruct k; live_identity.
Qed.

Lemma live_inputs k : rooted pool (occurrences (input k)).
Proof. apply rooted_exact,check_roots_exact. destruct k; by vm_compute. Qed.

Lemma five_inputs k :
  vector_keywords (args k) ≠ [] ->
  multiplicity value (occurrences (input k)) = 5.
Proof. destruct k; first by intros H;exfalso;apply H. all: by intros;vm_compute. Qed.

Lemma alias_counts :
  multiplicity value (final_roots Aliases (occurrences (input Aliases))) = 6 ∧
  multiplicity value (final_roots Duplicate (occurrences (input Duplicate))) = 5 ∧
  multiplicity value (final_roots BodyError (occurrences (input BodyError))) = 5 ∧
  multiplicity value (final_roots NoStorage (occurrences (input NoStorage))) = 5.
Proof. by vm_compute. Qed.

Lemma aliased_defaults :
  multiplicity defaults_tuple (occurrences (input ReturnDefaults)) = 0 ∧
  multiplicity defaults_tuple (final_roots ReturnDefaults
    (occurrences (input ReturnDefaults))) = 1.
Proof. by vm_compute. Qed.

Section Graph.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.

  Definition retained k := kept pool (input k) (result k) (final k).
  Definition balanced k := released ExtendedScene.services pool (input k) (result k) (final k).

  Theorem run k : ⊢ |==> retained k.
  Proof.
    exact (retain ExtendedScene.services pool (input k) (initial k) _ _
      closed_pool (live_inputs k) safe (schedule k)).
  Qed.

  Theorem discharge k : ⊢ |==> balanced k.
  Proof.
    iMod (run k) as "H". by iApply (ExtendedRun.close ExtendedScene.services pool with "H").
  Qed.
End Graph.
