From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership ExceptionSlot.
From SnakeEyes.CAPI Require Import HandleTable ExceptionFields ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionSlotState ExceptionSlotPointer.
Require SnakeEyes.Examples.Fields.Proof SnakeEyes.Examples.Fields.SlotAccess.

Section API.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : field.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation row := (pointer_row site m f tab).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation runtime := (ExceptionSlot.visible γ η site m f physical).
  Local Notation receiver := (ExceptionSlot.receiver γ site tab (λ _, emp%I)).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).

  Theorem pointer_getter api e :
    exception_reads f api e -∗
    ExceptionSlot.getter γ η site m f tab physical (λ _, emp%I) api.
  Proof. iIntros "#Hapi !>" (w rs err) "_". by iApply wp_pointer_read. Qed.

  (* Specialize f to Args, Trace or the appropriate link. The getter
     needs only a pointer row for the single field it reads. *)
  Theorem wp_client_pointer_get client api e :
    identifies site m ->
    fntbl_entry client (Proof.getter f api) -∗ exception_reads f api e -∗
    getter_spec m runtime receiver own f client.
  Proof.
    iIntros (Hid) "Hfn Hread".
    iApply (getter_api with "[Hfn Hread]"); first done.
    iApply (SlotAccess.wp_getter γ η site m tab physical (λ _, emp%I)
      f client api with "Hfn"). by iApply (pointer_getter with "Hread").
  Qed.
End API.
