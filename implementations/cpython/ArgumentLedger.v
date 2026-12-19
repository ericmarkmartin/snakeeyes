From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextActions ContextCases ArgsFinalizer
  ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership RootList RegisteredHeap ExtendedCoverage.
From SnakeEyes.CAPI Require Import Unary HandleTable.
Require SnakeEyes.CAPI.ExceptionSlot.
From SnakeEyes.CPython Require Import ReleaseCode ReferenceWrappers DropContinuation
  ExactCounts ExactCountUpdate ExactRoots ExactDisplay ArgumentDropPlan
  ArgumentExactFields ArgumentSnapshots.
Require SnakeEyes.Examples.ArgumentSwap.Counted.

Section Ledger.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation ref γ x := (ExceptionSlot.owned γ tab (λ _,emp%I) (ptr x) x).

  (* Initialize caller roots and all graph authority from the finite
     input heap. The initial cycle is permitted by graph closure. *)
  Lemma start_arguments twice (initial_storage released_storage : iProp Σ) :
    count_rows ptr (start_counts twice) -∗ argument_cell tab original -∗ initial_storage ==∗
    ∃ γ η, ref γ src ∗ ref γ target ∗ list_roots γ [spare;ContextCases.singleton] ∗
      Counted.state γ η (argument_machine tab initial_storage released_storage) (initial twice).
  Proof.
    iIntros "Hcounts Hrow Hstorage".
    iMod (initialized (before twice) callers original (closed twice) (inputs twice))
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Htarget & Hother)".
    iModIntro. iExists γ,η. iFrame "Hother".
    iSplitL "Hsrc"; first by iFrame.
    iSplitL "Htarget"; first by iFrame.
    iSplitL "Hfacts Hw"; first by iSplitL "Hfacts".
    iEval (rewrite -(displayed_counts _ _ _ _ _ _ (start_snapshot twice))) in "Hcounts".
    iFrame "Hcounts Hrow". by destruct twice.
  Qed.

  Lemma answer_state γ η order (initial_storage released_storage : iProp Σ) :
    Counted.state γ η (argument_machine tab initial_storage released_storage) (issued_live order)
    ⊣⊢ whole γ η removed result (post order) None ∗
      count_rows ptr (answer_counts order) ∗ argument_cell tab result ∗ released_storage.
  Proof. by rewrite -(displayed_counts _ _ _ _ _ _ (answer_snapshot order)). Qed.

  (* The caller can drop the returned owned result in either order.
     Both clients then leave exactly the same remaining physical counts. *)
  Theorem wp_drop_answer γ η drop xdec dealloc order :
    fntbl_entry drop (impl_Py_DecRef xdec) -∗ xdecref_entries xdec dealloc -∗
    root γ (answer order) -∗ whole γ η removed result (post order) None -∗
    count_rows ptr (answer_counts order) -∗
    WP call_ptr drop (ptr (answer order)) {{ _,
      whole γ η removed result rs None ∗ count_rows ptr (end_counts 1 3) }}.
  Proof.
    have Hshared : shared_after argument_outside argument_fixed removed rs (answer order).
    { right. by destruct order; vm_compute. }
    iIntros "Hapi Hdec Hx Hw Hcounts".
    iEval (rewrite -(displayed_counts _ _ _ _ _ _ (answer_snapshot order))) in "Hcounts".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hapi").
    iPoseProof (wp_exact_release γ η argument_outside argument_fixed ptr xdec dealloc
      removed result rs None (answer order) Hshared with "Hdec Hx [$Hw $Hcounts]") as "H".
    iApply (wp_wand with "H"). iIntros (_) "[$ Hcounts]".
    by rewrite -(displayed_counts _ _ _ _ _ _ closed_snapshot).
  Qed.
End Ledger.
