From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary HandleTable ExceptionSlot.
Require SnakeEyes.CAPI.ArgsSlot.
From SnakeEyes.CPython Require Import ReferenceCode Retain DropContinuation
  ExceptionFieldsCode ExceptionFieldAssign ExceptionSlotState ExceptionSlotPointer
  ExceptionSlotDrop ExceptionSlotEffect.

Section Arguments.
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
  Local Notation old w := (Some (args m w src)).
  Local Notation row := (pointer_row site m Args tab).
  Local Notation physical := (slot_physical site m Args tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m Args physical).
  Local Notation own x := (ExceptionSlot.owned γ tab (λ _, emp%I) (ptr x) x).
  Local Notation last := (slot_final γ η site m Args tab outside row).
  Local Notation dropped := (slot_after γ η site m Args tab outside row).

  Definition args_writes api cast inc xdec dealloc :=
    (fntbl_entry api (impl_PyException_SetArgs inc xdec cast) ∗
     fntbl_entry cast impl__PyBaseExceptionObject_cast ∗
     fntbl_entry inc impl_Py_INCREF ∗ xdecref_entries xdec dealloc)%I.

  (* The added reference belongs to the field. The caller retains
     its input occurrence throughout the drop of the old arguments. *)
  Lemma wp_args_commit api cast inc xdec dealloc w t rs err x (Q : iProp Σ) :
    args m t src = x ->
    args_writes api cast inc xdec dealloc -∗ own x -∗ current w rs err -∗
    (last dealloc (old w) t rs err Q ∧ (current t rs err -∗ Q)) -∗
    WP call_pair api (ptr src) (ptr x) {{ _, own x ∗ Q }}.
  Proof.
    iIntros (Ht) "(Hapi & Hcast & Hinc & Hdrop) Hx [Hs (Hrow & Hlow & Hhigh)] Hnext".
    iApply (wp_exception_assignment (Some inc) api cast xdec (ptr src) (val_of_loc (ptr x)) _
      (ex_intro _ _ (val_to_of_loc (ptr x))) with "Hapi Hcast").
    rewrite /assignment_step. iApply (wp_retain with "Hinc").
    iPoseProof (slot_borrow site m Args tab γ η outside x w rs err with "Hx Hs Hlow") as "Hcopy".
    iApply (can_retain_mono with "Hcopy").
    iIntros "(Hx & Hnew & Hs & Hlow)".
    iDestruct "Hrow" as (raw Hraw) "Hcell". iExists raw. iFrame "Hcell". iIntros "Hcell".
    iMod (pointer_installed site m Args tab γ η outside w t rs err (Some x) _
      (f_equal Some Ht) (val_to_of_loc (ptr x)) with "Hnew Hs Hlow Hhigh Hcell")
      as "[Hold Ht]".
    iPoseProof (wp_slot_drop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hraw
      with "Hdrop Hold Ht Hnext") as "Hrelease".
    iApply (wp_wand with "Hrelease"). by iIntros (_) "$".
  Qed.

  Theorem wp_PyException_SetArgs api cast inc xdec dealloc w t rs err x :
    commit m Args src (Some x) w t ->
    args_writes api cast inc xdec dealloc -∗
    quiet_drop site m Args row t err (old w) -∗
    last dealloc (old w) t rs err (dropped t rs err (old w)) -∗
    ArgsSlot.writing γ η site m tab physical (λ _, emp%I) api w rs err x.
  Proof.
    iIntros (Hcommit) "Hapi Hquiet Hlast Hself Hx Hw".
    have Ht : args m t src = x by apply Some_inj; exact (proj1 (proj2 Hcommit)).
    iApply wp_fupd.
    iPoseProof (slot_finish with "Hquiet Hlast") as "Hfinish".
    iPoseProof (wp_args_commit _ _ _ _ _ _ _ _ _ _ _ Ht
      with "Hapi Hx Hw Hfinish") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (_) "[Hx Hout]".
    iMod "Hout" as (after Hdrop) "Hw". iModIntro.
    iFrame "Hself Hx". iExists after. iFrame. iPureIntro. by exists t.
  Qed.
End Arguments.
