From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing EvalScene ExtendedScene
  ExtendedTrace CheckedTrace EvaluationErrors CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership RootList Collection RegisteredReply
  RegisteredProbe RegisteredTake ExtendedCoverage ExtendedShared ExtendedPool.
Require SnakeEyes.Iris.ExtendedExample.

Section Errors.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation pool := diagnostic_pool.

  Lemma live_inputs k : rooted pool (initial_roots k).
  Proof.
    have Hlive := proj2 (same_liveness EvalScene.pool (input k)) (ExtendedExample.live_inputs k).
    intros y Hy. by apply stays_live,Hlive.
  Qed.

  Theorem run k : ⊢ |==> retained pool (shared k) (outcome k) (final k).
  Proof.
    exact (retain ExtendedScene.services pool (shared k) diagnose (input k) (initial k)
      _ _ EvaluationErrors.closed (live_inputs k) (protects _) safe reporter
      (CheckedTrace.schedule k)).
  Qed.

  Definition inspect_calls k e cls :=
    (∃ γ η,group_facts γ (records pool) ∗ list_roots γ (shared k) ∗
      Contract.run (RegisteredProbe.entry (S:=scene) γ η) tt (λ before,
        ⌜before = Some cls⌝ ∗
        Contract.run (RegisteredTake.take (S:=scene) γ pool η) tt (λ item,
          RegisteredTake.reference γ (Some e) item ∗
          Contract.run (RegisteredProbe.entry (S:=scene) γ η) tt (λ after,
            ⌜after = None⌝ ∗
            registered γ pool η (final k,register (initial_roots k) (Some e)) None))))%I.

  Theorem inspect_result k e cls :
    outcome k = Raised e -> (e,cls) ∈ error_types -> ⊢ |==> inspect_calls k e cls.
  Proof.
    iIntros (Herror Hclass). iMod (run k) as "H".
    iDestruct "H" as (γ η) "(Hfacts & Hloans & Hr)".
    iEval (rewrite Herror) in "Hr". iDestruct "Hr" as "[_ Hw]".
    iModIntro. iExists γ,η. iFrame "Hfacts Hloans".
    rewrite -(class_of_pending e cls Hclass).
    by iApply (inspect γ η pool (final k) (initial_roots k) (Some e) with "Hw").
  Qed.

  Definition captured k e :=
    (∃ γ η,group_facts γ (records pool) ∗ list_roots γ (shared k) ∗
      root γ e ∗
      registered γ pool η (final k,register (initial_roots k) (Some e)) None)%I.

  (* Realize both class observations and the transfer. The first
     observation describes the pending error. The second is empty. *)
  Theorem capture k e cls :
    inspect_calls k e cls ==∗ captured k e.
  Proof.
    iDestruct 1 as (γ η) "(Hfacts & Hloans & H)".
    iMod (RegisteredProbe.realize (S:=scene) γ η tt _ with "H") as (before) "[%Hbefore H]".
    iMod (RegisteredTake.realize γ pool η tt _ with "H") as (obj) "[[%Hobj Hroot] H]".
    iMod (RegisteredProbe.realize (S:=scene) γ η tt _ with "H") as (after) "[%Hafter Hw]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem no_storage : ⊢ |==> inspect_calls NoStorage memory_error memory_class.
  Proof. apply inspect_result; [done|by left]. Qed.

  Theorem rejected : ⊢ |==> inspect_calls Duplicate arity_error arity_class.
  Proof. apply inspect_result; [done|right; by left]. Qed.
End Errors.
