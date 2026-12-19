From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership RegisteredContext.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionSlotState ExceptionSlotDrop.

Section Effects.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : field.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Variable row : W -> iProp Σ.
  Local Notation get := (Iris.ExceptionSlot.value site m f).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m f physical).
  Local Notation last := (slot_final γ η site m f tab outside row).

  (* A drop that does not invoke a finalizer can still be recorded
     in the history. It leaves the installed edge and all counts
     alone once the consumed occurrence has been removed. *)
  Lemma slot_relabel w t rs err :
    get t = get w ->
    (row w -∗ row t) -∗ current w rs err ==∗ current t rs err.
  Proof.
    iIntros (Hget) "Hrow [Hs (Hr & Hlow & Hhigh)]".
    rewrite /ExceptionSlot.state /slot_physical !RegisteredContext.unpack Hget.
    iDestruct "Hs" as "(Hs & Hvar & Herr)".
    iMod (ghost_var_update (t,err) with "Hvar") as "Hvar". iModIntro.
    iFrame "Hs Hvar Herr Hlow Hhigh". by iApply "Hrow".
  Qed.

  Definition slot_after w rs err old :=
    (∃ after, ⌜clear_effect (release_field m err) old w after⌝ ∗ current after rs err)%I.

  Definition quiet_drop w err old :=
    (∃ after, ⌜clear_effect (release_field m err) old w after ∧ get after = get w⌝ ∗
      (row w -∗ row after))%I.

  Lemma slot_finish dealloc w rs err old :
    quiet_drop w err old -∗ last dealloc old w rs err (slot_after w rs err old) -∗
    last dealloc old w rs err (|==> slot_after w rs err old)%I ∧
    (current w rs err -∗ |==> slot_after w rs err old).
  Proof.
    iIntros "Hsurvive Hlast". iSplit.
    - destruct old as [x|]; last done. iIntros "Hdying".
      iApply (wp_wand with "(Hlast Hdying)"). by iIntros (_) "$".
    - iDestruct "Hsurvive" as (t [Hstep Hget]) "Hrow".
      iIntros "Hw". iMod (slot_relabel _ _ _ _ Hget with "Hrow Hw") as "Ht".
      iModIntro. iExists t. by iFrame.
  Qed.
End Effects.
