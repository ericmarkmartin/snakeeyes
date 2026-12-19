From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing EvalScene CacheProgram
  ExtendedScene CheckedTrace EvaluationErrors.
From SnakeEyes.Iris Require Import Ownership Collection RootList ArgumentList
  RegisteredReply RegisteredRetry RegisteredResult CountedGraph ExtendedInputs
  ExtendedCoverage ExtendedShared ExtendedPool ExtendedRetry.
Require SnakeEyes.Iris.ExtendedDiagnostics.
From SnakeEyes.Runtime Require Import RetryScene.

Local Notation pool := diagnostic_pool.
Local Notation loans := (shared Aliases).
Local Notation rs := (initial_roots Aliases).
Local Notation invoke := (ExtendedScene.services).

Lemma covered k : covers loans (slots (input k)).
Proof.
  intros y Hy. apply elem_of_remove_dups.
  change (y ∈ slots (input Aliases)). destruct k; cbn in Hy |- *; set_solver.
Qed.

Definition ordinary t := register (register rs (saved t)) (issued Some (answer t)).
Definition all_roots t := with_indicator (ordinary t) (pending (answer t)).

Lemma same_error_counts :
  multiplicity body_error rs = 0 ∧
  multiplicity body_error (ordinary RaisesTwice) = 1 ∧
  multiplicity body_error (all_roots RaisesTwice) = 2 ∧
  multiplicity body_error (with_indicator rs (Some body_error)) = 1.
Proof. by vm_compute. Qed.

Lemma different_errors :
  multiplicity arity_error (all_roots RaisesAfterCorrection) = 1 ∧
  multiplicity body_error (all_roots RaisesAfterCorrection) = 1 ∧
  multiplicity body_error (ordinary RaisesAfterCorrection) = 0.
Proof. by vm_compute. Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation held γ := (list_roots γ loans).
  Local Notation current γ η := (registered γ pool η).

  Definition retained t :=
    (∃ γ η,facts γ ∗ held γ ∗
      RegisteredRetry.returned γ pool η rs (saved t) (answer t) (finish t))%I.

  Theorem execute t : ⊢ |==> retained t.
  Proof.
    iMod (initialized pool loans (start t) EvaluationErrors.closed
      (ExtendedDiagnostics.live_inputs Aliases)) as (γ η) "(Hfacts & Ha & Hw)".
    iMod (ExtendedRetry.execute invoke pool (announce t) loans γ η (input (before t))
      (input Aliases) (start t) rs (saved t) (answer t) (finish t)
      safe reporter (covered _) (covered _) (RetryScene.schedule t)
      with "Ha Hw") as "[Ha Hr]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Definition closed_state t :=
    close_with ExtendedScene.drop (answer t)
      (close_saved ExtendedScene.drop (saved t) (answer t) (finish t)).

  Theorem close t :
    retained t ==∗ ∃ γ η,facts γ ∗ held γ ∗
      current γ η (closed_state t,rs) (pending (answer t)).
  Proof.
    iDestruct 1 as (γ η) "(Hfacts & Ha & Hr)".
    iMod (release_both γ pool η ExtendedScene.drop with "Hr") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  (* The caller drops the old exception while the same exception is
     pending from the second call. The release sees that indicator. *)
  Theorem same_error :
    ⊢ |==> ∃ γ η,facts γ ∗ held γ ∗
      current γ η (ExtendedScene.log (finish RaisesTwice)
        (Release body_error (Some body_error) None),rs) (Some body_error).
  Proof.
    iMod (execute RaisesTwice) as "H". by iApply (close RaisesTwice with "H").
  Qed.
End Example.
