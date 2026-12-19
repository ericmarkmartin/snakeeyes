From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception Errors ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership ExceptionSlot.
From SnakeEyes.CAPI Require Import HandleTable ExceptionFields ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionSlotState
  ExceptionSlotDrop ExceptionSlotEffect ExceptionCauseState ExceptionCauseWrite.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.SlotAccess.

Section API.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation f := (Link Cause).
  Local Notation src := (owner site).
  Local Notation get w := (linked m Cause w src).
  Local Notation row := (cause_row site m tab).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation runtime := (ExceptionSlot.visible γ η site m f physical).
  Local Notation receiver := (ExceptionSlot.receiver γ site tab (λ _, emp%I)).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).
  Local Notation last := (slot_final γ η site m f tab outside row).
  Local Notation dropped := (slot_after γ η site m f tab outside row).

  Theorem cause_getter api e :
    exception_reads f api e -∗
    ExceptionSlot.getter γ η site m f tab physical (λ _, emp%I) api.
  Proof. iIntros "#Hapi !>" (w rs err) "_". by iApply wp_PyException_GetCause. Qed.

  Theorem wp_client_get_cause client api e :
    identifies site m ->
    fntbl_entry client (impl_client_cause api) -∗ exception_reads f api e -∗
    getter_spec m runtime receiver own f client.
  Proof.
    iIntros (Hid) "Hfn Hread".
    iApply (getter_api with "[Hfn Hread]"); first done.
    iApply (SlotAccess.wp_getter γ η site m tab physical (λ _, emp%I) f client api with "Hfn"). by iApply (cause_getter with "Hread").
  Qed.

  Variable write : W -> option Id -> W.

  Definition cause_cleanup dealloc :=
    (□ ∀ w value rs err, ⌜instance_of (view m) w src = Some src⌝ -∗
      quiet_drop site m f row (write w value) err (get w) ∗
      last dealloc (get w) (write w value) rs err
        (dropped (write w value) rs err (get w)))%I.

  Theorem cause_setter api cast xdec dealloc :
    commits site m f write ->
    cause_writes api cast xdec dealloc -∗ cause_cleanup dealloc -∗
    ExceptionSlot.setter γ η site m f tab physical (λ _, emp%I) api.
  Proof.
    intros Hcommit. iIntros "#Hapi #Hclean !>" (w rs err new v Hw).
    iDestruct ("Hclean" $! w new rs err with "[//]") as "[Hquiet Hlast]".
    by iApply (wp_PyException_SetCause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Hcommit w new Hw) with "Hapi Hquiet Hlast").
  Qed.

  Theorem wp_client_set_cause client api cast xdec dealloc :
    identifies site m -> commits site m f write ->
    fntbl_entry client (impl_client_set_cause api) -∗
    cause_writes api cast xdec dealloc -∗ cause_cleanup dealloc -∗
    set_link_spec m runtime receiver own Cause client.
  Proof.
    iIntros (Hid Hcommit) "Hfn Hapi Hclean".
    iApply (setter_api γ η site m f tab physical (λ _, emp%I) _ _ with "[Hfn Hapi Hclean]");
      [done|done|].
    iApply (SlotAccess.wp_setter γ η site m Cause tab physical (λ _, emp%I)
      client api with "Hfn").
    by iApply (cause_setter with "Hapi Hclean").
  Qed.
End API.
