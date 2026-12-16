From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods VectorCall ArgumentStack
  StackScene StackTrace.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList Loan Methods Ownership
  ObjectCall Publication GraphHandles RootList Realization RealizePublication RealizeResult
  VectorForward ArgumentStack StackEntry StackExport AreaLedger StackState StackBuffer StackScene.

Section Linked.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Existing Instance objects_rootsG.
  Variable γ : object_names.
  Variable η χ : gname.
  Local Notation runtime := (state γ η χ).
  Local Notation handle := (graph_handle γ).
  Local Notation hold := (root γ).

  Definition worker := method_call (allocator γ η) (call γ η) (lookup γ η) (release γ η).
  Definition entry := exported MethodEntry worker identity_binding publish_logical
    (@eq (option nat)) handle.

  Lemma worker_spec :
    ⊢ stack_service model memory runtime hold MethodEntry worker.
  Proof.
    iApply (implement_method with "[] [] [] []").
    - iApply lookup_spec.
    - iApply (dispatch_service γ model memory (extra γ η χ) (lease χ)
        (allocator γ η) (call γ η) with "[] [] []").
      + iApply acquire_area.
      + iApply release_area.
      + iApply StackScene.call_spec.
    - iApply release_spec.
    - iApply positional_reentry.
  Qed.

  Theorem entry_spec arity :
    ⊢ stack_arguments model memory runtime handle MethodEntry arity entry.
  Proof.
    iApply (export_stack γ model memory (extra γ η χ) with "[] [] []").
    - iApply logical_loan.
    - iApply worker_spec.
    - iApply logical_publication.
  Qed.

  Lemma realize_worker : realizable worker.
  Proof.
    apply realize_method; [apply realize_lookup| |apply realize_release].
    apply realize_buffer; [apply realize_acquire|apply realize_free|apply realize_call].
  Qed.

  Lemma realize_entry :
    realizes_with entry (λ out, ∃ v, result_reference (@eq (option nat)) handle out v)%I.
  Proof.
    apply realize_export; [apply realize_identity|apply realize_worker|apply realize_logical].
  Qed.
  Local Notation args := ([(6,6);(9,9);(6,6);(6,6);(6,6);(6,6);(6,6)] : list (nat * nat)).
  Local Notation loans := ([(6,6);(9,9)] : list (nat * nat)).


  Lemma run_single w :
    runtime w None -∗ hold 6 -∗ hold 9 -∗
    run_effect runtime entry words (invoke_stack model memory MethodEntry words) w
      (λ _ _, hold 6 ∗ hold 9).
  Proof.
    iIntros "Hw Hx Hn".
    iPoseProof (entry_spec 7) as "#H".
    iPoseProof ("H" $! args loans w with "[] [Hx Hn] Hw") as "Hrun".
    { iPureIntro. split; first done. split; last done. intros a. rewrite !elem_of_cons. tauto. }
    { rewrite /borrowed_list !big_sepL_cons big_sepL_nil. by iFrame. }
    iApply (run_wand entry with "Hrun"). iIntros (out) "Hr".
    iDestruct "Hr" as (after Hstep) "[Hl Hw]".
    iEval (rewrite /borrowed_list !big_sepL_cons) in "Hl".
    iDestruct "Hl" as "([_ Hx] & [_ Hn] & _)".
    iExists after. by iFrame.
  Qed.

  Theorem execute w :
    let r := method_run w in
    runtime w None -∗ hold 6 -∗ hold 9 ==∗
    runtime r.2 (pending r.1) ∗ hold 6 ∗ hold 9 ∗ success_refs hold r.1.
  Proof.
    iIntros (r) "Hw Hx Hn".
    iPoseProof (run_single w with "Hw Hx Hn") as "Hrun".
    iMod (realize_effect_at runtime entry _ words _ w r.1 r.2 _
      realize_entry (method_exact w) with "Hrun") as "(Hv & [Hx Hn] & Hw)".
    iDestruct "Hv" as (v) "Hv". iDestruct (reference_exact with "Hv") as "[_ Hout]".
    iModIntro. iFrame "Hw Hx Hn". by destruct r.1.
  Qed.
End Linked.
