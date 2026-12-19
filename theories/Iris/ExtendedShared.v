From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram
  ExtendedStages ExtendedProgram CheckedProgram EvalScene ExtendedScene ExtendedTrace CheckedTrace.
From SnakeEyes.Iris Require Import Ownership Collection ArgumentList RootList
  Loan LoanFrame OperatorPhase CountedTransition RegisteredReply RegisteredResult
  RegisteredRequired ExtendedInputs ExtendedProgram CheckedProgram ExtendedCoverage.
Require SnakeEyes.Iris.ExtendedExample SnakeEyes.Iris.CheckedExample.

Section Loans.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable loans : list Id.
  Local Notation borrow := (resources (member loans)).
  Local Notation state γ η := (protected γ pool η loans).
  Local Notation hold γ := (root γ).
  Local Notation service γ η := (ExtendedProgram.entry c pool γ η).

  (* Protect the list once for the entire call. The implementation
     lends membership for individual slots and returns the list on
     success, on a clear miss and on exception. *)
  Theorem implement γ η : supported c pool ->
    ⊢ loan_operation (state γ η) borrow (accepted_ref (hold γ))
      (evaluate (Runtime.ExtendedProgram.counted c)) (service γ η).
  Proof.
    intros Hsafe. rewrite /protected -loan_frame.
    iApply (ExtendedProgram.implement c pool _ _ _ Hsafe).
  Qed.

  Variable explain : S -> Id * S.
  Local Notation rs := (occurrences loans).

  Definition retained out t :=
    (∃ γ η,group_facts γ (records pool) ∗ list_roots γ loans ∗
      RegisteredResult.returned γ pool η rs out t)%I.

  Definition released out t :=
    (∃ γ η,group_facts γ (records pool) ∗ list_roots γ loans ∗
      CountedTransition.counted γ pool η
        (close_with (Runtime.ExtendedVectorProgram.drop (storage c)) out t)
        rs (pending out))%I.

  Theorem retain x s out t :
    heap_closed pool -> rooted pool rs -> covers loans (slots x) ->
    supported c pool -> ready pool explain -> CheckedProgram.run c explain x s = (out,t) ->
    ⊢ |==> retained out t.
  Proof.
    iIntros (Hclosed Hlive Hcover Hsafe Herr Hrun).
    iMod (initialized pool loans s Hclosed Hlive) as (γ η) "(Hfacts & Hloans & Hw)".
    iMod (CheckedProgram.execute c pool explain γ η (LoanFrame.kept (list_roots γ loans) borrow)
      x s rs out t Hsafe Herr Hrun with "[Hloans] Hw") as "[[Hloans _] Hr]".
    { rewrite /LoanFrame.kept coverage. by iFrame. }
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem close out t : retained out t ==∗ released out t.
  Proof.
    iIntros "H". iDestruct "H" as (γ η) "(Hfacts & Ha & Hr)".
    iMod (release_with γ pool η (Runtime.ExtendedVectorProgram.drop (storage c))
      _ _ _ with "Hr") as "Hw". iModIntro. iExists γ,η. by iFrame.
  Qed.
End Loans.

Definition shared k := distinct (input k).
Definition initial_roots k := occurrences (shared k).

Lemma alias_counts :
  multiplicity value (initial_roots Aliases) = 1 ∧
  multiplicity value (final_roots Aliases (initial_roots Aliases)) = 2 ∧
  multiplicity value (final_roots NoStorage (initial_roots NoStorage)) = 1 ∧
  multiplicity value (final_roots Duplicate (initial_roots Duplicate)) = 1 ∧
  multiplicity left_key (final_roots Duplicate (initial_roots Duplicate)) = 1.
Proof. by vm_compute. Qed.

Section Scene.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.

  Theorem run k : ⊢ |==> retained pool (shared k) (outcome k) (final k).
  Proof.
    have Hlive := proj2 (same_liveness pool (input k)) (ExtendedExample.live_inputs k).
    exact (retain ExtendedScene.services pool (shared k) diagnose (input k) (initial k)
      _ _ closed_pool Hlive (protects _) ExtendedExample.safe CheckedExample.memory_live
      (CheckedTrace.schedule k)).
  Qed.

  Theorem discharge k :
    ⊢ |==> released ExtendedScene.services pool (shared k) (outcome k) (final k).
  Proof.
    iMod (run k) as "H". by iApply (close ExtendedScene.services pool (shared k) with "H").
  Qed.
End Scene.
