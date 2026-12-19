From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Reference HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import DropContinuation ExceptionFieldsCode
  ExceptionSuppression ExceptionCauseAssign ExceptionSlotState ExceptionSlotDrop
  ExceptionSlotEffect ExceptionCauseState.

Section Write.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation get w := (linked m Cause w src).
  Local Notation f := (Link Cause).
  Local Notation row := (cause_row site m tab).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m f physical).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).
  Local Notation writer := (ExceptionSlot.writing γ η site m f tab physical (λ _, emp%I)).
  Local Notation last := (slot_final γ η site m f tab outside row).
  Local Notation dropped := (slot_after γ η site m f tab outside row).

  Definition cause_writes api cast xdec dealloc :=
    (fntbl_entry api (impl_PyException_SetCause xdec cast) ∗
     fntbl_entry cast impl__PyBaseExceptionObject_cast ∗ xdecref_entries xdec dealloc)%I.

  Lemma wp_cause_commit api cast xdec dealloc w t rs err new v (Q : iProp Σ) :
    commit m f src new w t ->
    cause_writes api cast xdec dealloc -∗ optional_ref own new v -∗
    current w (register rs new) err -∗
    (last dealloc (get w) t rs err Q ∧ (current t rs err -∗ Q)) -∗
    WP Call (Val api) [Val self; Val v] {{ _, Q }}.
  Proof.
    iIntros ((_ & Ht & Hkeep & Hflag)) "(Hapi & Hcast & Hdrop) Hv [Hs (Hrow & Hlow & Hhigh)] Hnext".
    iEval (rewrite slot_optional) in "Hv". iDestruct "Hv" as "[%Hv Hnew]".
    iDestruct "Hrow" as "[(%raw & %Hraw & Hcell) (Hbyte & Hctx & %Hfixed)]".
    iApply (wp_cause_assignment _ _ _ _ _ _ _ _ (ex_intro _ _ Hv)
      with "Hapi Hcast Hcell Hbyte").
    iIntros "Hcell Hbyte".
    iMod (slot_installed site m f tab outside row γ η w t rs err new Ht
      with "Hnew Hs Hlow Hhigh [Hcell Hbyte Hctx]") as "[Hold Ht]".
    { have Hctx : linked m ContextLink t src = linked m ContextLink w src :=
        Hkeep (Link ContextLink) ltac:(discriminate).
      change (get t = new) in Ht.
      rewrite /cause_row /fixed_context Ht Hflag Hctx. iFrame "Hctx Hbyte".
      iSplit; last done. iExists v. by iFrame. }
    by iApply (wp_slot_drop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hraw
      with "Hdrop Hold Ht Hnext").
  Qed.

  (* The finalizer case gets the committed row. The quiet branch
     can record the drop without mutating the installed fields. *)
  Theorem wp_PyException_SetCause api cast xdec dealloc w t rs err new v :
    commit m f src new w t ->
    cause_writes api cast xdec dealloc -∗
    quiet_drop site m f row t err (get w) -∗
    last dealloc (get w) t rs err (dropped t rs err (get w)) -∗
    writer api w rs err new v.
  Proof.
    iIntros (Hcommit) "Hapi Hquiet Hlast Hself Hv Hw".
    iApply wp_fupd.
    iPoseProof (slot_finish with "Hquiet Hlast") as "Hfinish".
    iPoseProof (wp_cause_commit _ _ _ _ _ _ _ _ _ _ _ Hcommit
      with "Hapi Hv Hw Hfinish") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (_) "Hout".
    iMod "Hout" as (after Hdrop) "Hw". iModIntro.
    iFrame "Hself". iExists after. iFrame. iPureIntro. by exists t.
  Qed.
End Write.
