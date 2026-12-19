From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing CheckGraph EvalScene
  ExtendedScene EvaluationErrors CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership Methods Collection RootList GraphIndicator
  ExtendedShared ExtendedPool RegisteredResult RegisteredRetry RegisteredSweep RegisteredProbe
  RetryExample RootRelease RetrySweep.
From SnakeEyes.Runtime Require Import RetryScene.

Local Notation rs := (initial_roots Aliases).
Local Notation pool := diagnostic_pool.
Local Notation loans := (shared Aliases).
Definition released t := lost rs (saved t) (answer t) pool.
Definition remaining t := sweep pool (at_return rs (answer t)).
Definition resume t := close_saved ExtendedScene.drop (saved t) (answer t) (finish t).

(* This fixture has no traceback or context edges. When the second
   exception differs, the first and its class both lose their last
   path at the second sweep. The pending object and its class survive. *)
Lemma separate :
  released RaisesAfterCorrection !! arity_error =
    Some (ObjectRecord arity_class Ordinary ∅ []) ∧
  released RaisesAfterCorrection !! arity_class =
    Some (ObjectRecord 0 (ClassBases []) ∅ []) ∧
  live (remaining RaisesAfterCorrection) body_error ∧
  is_class (remaining RaisesAfterCorrection) body_class.
Proof. rewrite -check_live_exact -check_class_exact. by vm_compute. Qed.

Lemma transient :
  released RecoversVector !! memory_error =
    Some (ObjectRecord memory_class Ordinary ∅ []) ∧
  live (remaining RecoversVector) value.
Proof. rewrite -check_live_exact. by vm_compute. Qed.

Lemma repeated : released RaisesTwice = ∅.
Proof.
  apply (same_pending pool rs body_error); first exact EvaluationErrors.closed.
  intros x Hx. change (x ∈ (rs ⊎ {[+ body_error +]}) ⊎ {[+ body_error +]}) in Hx.
  rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_disj_union in Hx.
  destruct Hx as [[Hx|Hx]|Hx]; first exact (ExtendedDiagnostics.live_inputs Aliases x Hx).
  all: apply gmultiset_elem_of_singleton in Hx; subst x; apply check_live_exact; by vm_compute.
Qed.

Lemma body_kind : pending_class pool body_error = body_class.
Proof. apply class_of_pending. do 2 right. by left. Qed.

Section Observe.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation held γ := (list_roots γ loans).

  Definition probe γ η t :=
    inspection rs (saved t) (answer t) pool γ η (finish t) ExtendedScene.drop.

  Lemma collect γ η t :
    facts γ -∗ RegisteredRetry.returned γ pool η rs (saved t) (answer t) (finish t)
    ==∗ probe γ η t ∗ retired_facts γ (released t).
  Proof.
    iIntros "Hfacts Hr".
    iMod (sweep_both rs (saved t) (answer t) pool γ η (finish t)
      with "Hfacts Hr") as "H".
    by iApply (inspect_saved with "H").
  Qed.

  Theorem execute t :
    ⊢ |==> ∃ γ η,held γ ∗ probe γ η t ∗ retired_facts γ (released t).
  Proof.
    iMod (RetryExample.execute t) as (γ η) "(Hfacts & Ha & Hr)".
    iMod (collect γ η t with "Hfacts Hr") as "[Hprobe Hd]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Definition body_probe γ η t :=
    Contract.run (RegisteredProbe.entry (S:=scene) γ η) tt (λ cls,
      ⌜cls = Some body_class⌝ ∗
      observed γ η pool rs (Some body_error) (resume t))%I.

  Lemma probe_body γ η t :
    answer t = Raised body_error -> probe γ η t -∗ body_probe γ η t.
  Proof.
    iIntros (Hout) "H".
    rewrite /probe /inspection /body_probe /resume Hout /= body_kind.
    by iDestruct "H" as "[_ $]".
  Qed.

  (* The old name error has retired. The caller can still borrow
     the later body error's class from the indicator. *)
  Theorem report :
    ⊢ |==> ∃ γ η,held γ ∗ retired γ arity_error ∗ retired γ arity_class ∗
      body_probe γ η RaisesAfterCorrection.
  Proof.
    iMod (execute RaisesAfterCorrection) as (γ η) "(Ha & Hprobe & #Hd)".
    iModIntro. iExists γ,η. iFrame "Ha".
    iSplit; first by iApply (retired_member _ _ _ _ (proj1 separate) with "Hd").
    iSplit; first by iApply (retired_member _ _ _ _ (proj1 (proj2 separate)) with "Hd").
    by iApply (probe_body with "Hprobe").
  Qed.

  Theorem pending_again :
    ⊢ |==> ∃ γ η,held γ ∗ body_probe γ η RaisesTwice.
  Proof.
    iMod (execute RaisesTwice) as (γ η) "(Ha & Hprobe & _)".
    iModIntro. iExists γ,η. iFrame "Ha". by iApply (probe_body with "Hprobe").
  Qed.
End Observe.
