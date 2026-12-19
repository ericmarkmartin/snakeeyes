From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import ReferenceCode ReleaseCode ReferenceWrappers
  Retain DropContinuation ExceptionSlotState ExceptionSlotPointer ExceptionSlotDrop
  ExceptionTraceFrame ExceptionTraceState ExceptionTraceStore.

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
  Local Notation own x := (ExceptionSlot.owned γ tab (λ _, emp%I) (ptr x) x).
  Local Notation last := (slot_final γ η site m Trace tab outside row).

  Definition traceback_references e inc immortal dealloc :=
    (fntbl_entry (tb_new e) (impl__Py_NewRef inc) ∗
     fntbl_entry inc impl_Py_INCREF ∗
     fntbl_entry (tb_xdec e) (impl_Py_XDECREF (tb_dec e)) ∗
     fntbl_entry (tb_dec e) (impl_Py_DECREF dealloc immortal) ∗
     fntbl_entry immortal impl_snakeeyes_immortal_bit)%I.

  (* The field read precedes Py_NewRef. Keep its bytes outside the
     count loan until the new pointer has actually been installed. *)
  Lemma trace_store_counts e inc immortal dealloc w t rs x (Q R : iProp Σ) :
    get t = Some x ->
    traceback_references e inc immortal dealloc -∗ own x -∗ current w rs None -∗
    (last dealloc (get w) t rs None Q ∧ (current t rs None -∗ Q)) -∗
    (own x -∗ Q -∗ R) -∗ tb_store e (ptr src) (ptr x) R.
  Proof.
    iIntros (Ht) "(Hretain & Hinc & Hxdec & Hdec & Hbit) Hx
      [Hs ((Hslot & Hheaders) & Hlow & Hhigh)] Hfinish Hnext".
    iDestruct "Hslot" as (raw Hraw) "Hcell".
    iExists raw. iFrame "Hcell".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc _) with "Hretain").
    iApply (wp_retain with "Hinc").
    iPoseProof (slot_borrow site m Trace tab γ η outside x w rs None
      with "Hx Hs Hlow") as "Hcopy".
    iApply (can_retain_mono with "Hcopy").
    iIntros "(Hx & Hnew & Hs & Hlow)". iSplit; first done. iIntros "Hcell".
    iMod (trace_installed site m tab γ η outside w t rs (Some x) _ Ht (val_to_of_loc (ptr x))
      with "Hnew Hs Hlow Hhigh Hheaders Hcell") as "[Hold Ht]".
    iAssert (xdecref_entries (tb_xdec e) dealloc) with "[Hxdec Hdec Hbit]" as "Hdrop".
    { iExists (tb_dec e), immortal. by iFrame. }
    iPoseProof (wp_slot_drop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hraw
      with "Hdrop Hold Ht Hfinish") as "Hrelease".
    iApply (wp_wand with "Hrelease"). iIntros (_) "HQ". by iApply ("Hnext" with "Hx HQ").
  Qed.
End Counts.
