From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership Tracing.
From SnakeEyes.CAPI Require Import HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import Headers HeaderTests Release ExceptionSlotState
  ExceptionSlotDrop ExceptionTraceFrame ExceptionTraceState ExceptionTraceCounts
  ExceptionTraceClear.

Section Counts.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab).
  Local Notation get w := (traceback (view m) w src).
  Local Notation row := (trace_row site m tab).
  Local Notation physical := (slot_physical site m Trace tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m Trace physical).
  Local Notation last := (slot_final γ η site m Trace tab outside row).

  Lemma trace_previous_test w rs :
    current w rs None -∗ □ wp_if_precond (location tab (get w)).
  Proof.
    iIntros "[[[Hs _] _] [ [_ Hheaders] _]]".
    iDestruct (trace_valid with "Hs") as %[Hclosed _].
    change (heap_closed (ContextEdge.heap site (get w))) in Hclosed.
    remember (get w) as old eqn:Hold. destruct old as [x|]; last by iIntros "!>"; iApply wp_if_precond_null.
    iPoseProof (class_cell_valid ptr _ x (ContextEdge.target site x Hclosed)) as "#Hvalid".
    iDestruct ("Hvalid" with "Hheaders") as "[#Hbounds _]".
    iIntros "!>". by iApply wp_if_precond_alloc.
  Qed.

  Lemma trace_clear_counts e inc immortal dealloc w t rs (Q R : iProp Σ) :
    get t = None ->
    traceback_references e inc immortal dealloc -∗ current w rs None -∗
    (last dealloc (get w) t rs None (|==> Q)%I ∧ (current t rs None -∗ |==> Q)) -∗
    (Q -∗ R) -∗ tb_clear e (ptr src) (|==> R)%I.
  Proof.
    iIntros (Ht) "(_ & _ & _ & Hdec & Hbit) Hw Hfinish Hnext".
    iDestruct (trace_previous_test with "Hw") as "#Hvalid".
    iDestruct "Hw" as "[Hs ((Hslot & Hheaders) & Hlow & Hhigh)]".
    iDestruct "Hslot" as (raw Hraw) "Hcell".
    change (val_to_loc raw = Some (location tab (get w))) in Hraw.
    iExists raw, (location tab (get w)). iSplit; first done.
    iFrame "Hvalid Hcell". destruct (decide (location tab (get w) = NULL_loc)) as [Hz|Hnz].
    - iIntros "Hcell".
      have Hempty : get w = None.
      { destruct (get w) as [x|]; last done. exfalso.
        change (ptr x = NULL_loc) in Hz. apply (nonnull tab x). by rewrite Hz. }
      have Hraw' : val_to_loc raw = Some (location tab None) by rewrite -Hempty.
      iMod (trace_installed site m tab γ η outside w t rs None raw Ht Hraw'
        with "[] Hs Hlow Hhigh Hheaders Hcell") as "[_ Ht]"; first done.
      iDestruct "Hfinish" as "[_ Hstay]".
      iEval (rewrite Hempty) in "Ht". iMod ("Hstay" with "Ht") as "HQ".
      iModIntro. by iApply "Hnext".
    - iIntros "Hcell".
      iMod (trace_installed site m tab γ η outside w t rs None NULL Ht (val_to_of_loc NULL_loc)
        with "[] Hs Hlow Hhigh Hheaders Hcell") as "[Hold Ht]"; first done.
      destruct (val_of_to_loc _ _ Hraw) as [->|[_ Hbad]]; last contradiction.
      destruct (get w) as [x|] eqn:Hget; last done.
      iPoseProof (slot_release γ η site m Trace tab outside row dealloc t rs None x (|==> Q)%I
        with "Hold Ht Hfinish") as "Hrelease".
      iPoseProof (release_nonnull with "Hdec Hbit Hrelease") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (_) "HQ".
      iMod "HQ" as "HQ". iModIntro. by iApply "Hnext".
  Qed.
End Counts.
