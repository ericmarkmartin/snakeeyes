From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects RepeatCall VectorCall
  StackScene StackTrace StackRepeated.
From SnakeEyes.Iris Require Import Contract Loan Methods Publication Reference Ownership
  VectorRelease GraphHandles Realization RealizePublication VectorArguments RepeatCall RepeatExecution
  StackState StackExport StackTrace.

Section Execution.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η χ : gname.
  Local Notation runtime := (state γ η χ).
  Local Notation hold := (root γ).
  Local Notation handle := (graph_handle γ).
  Local Notation keep := ((hold 6 ∗ hold 9)%I).
  Local Notation raw := (raw_call MethodEntry (worker γ η) identity_binding publish_logical).
  Local Notation valid := (λ _ : scene, True).

  Lemma realize_method_entry : realizable raw.
  Proof.
    apply realize_raw; [apply realize_identity|apply realize_worker|apply realize_logical].
  Qed.

  Theorem execute_repeated m :
    keep -∗ runtime (start m) None ==∗
    keep ∗ success_refs hold (returned m) ∗ runtime (final m) (pending (returned m)).
  Proof.
    iIntros "Hkeep Hw".
    have Hready : ready_again step valid (start m) by split; done.
    iMod (repeat_exact runtime handle (@eq (option nat)) (λ _,True%I) keep valid step
      no_change raw words (graph_drop γ) (start m) _ _
      Hready realize_method_entry (realize_drop γ) (repeated m)
      with "[] [] [] Hkeep Hw") as "[$ H]".
    - iIntros "!>" (w _) "[Hx Hn] Hw". by iApply (run_single with "Hw Hx Hn").
    - iApply release_result.
    - iIntros "!>" (h x) "$".
    - iModIntro. iDestruct "H" as (v) "H". destruct (returned m) as [x|e].
      + iDestruct "H" as "[Hv $]". iDestruct (reference_exact with "Hv") as "[_ $]".
      + iDestruct "H" as "[_ $]". done.
  Qed.
End Execution.
