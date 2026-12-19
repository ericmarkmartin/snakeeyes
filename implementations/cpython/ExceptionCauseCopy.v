From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception ExceptionFields ContextEdge
  ContextActions CauseActions.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionSlotState
  ExceptionSlotDrop ExceptionSlotGuard ExceptionSlotEffect ExceptionCauseState ExceptionCauseWrite.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof SnakeEyes.Examples.Fields.Cause.

Section Transfer.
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
  Local Notation self := (address tab src).
  Local Notation other w := (linked m ContextLink w src).
  Local Notation old w := (linked m Cause w src).
  Local Notation row := (cause_row site m tab).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation state := (ExceptionSlot.state γ η site m f physical).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I) self src).
  Local Notation last := (slot_final γ η site m f tab outside row).
  Local Notation dropped := (slot_after γ η site m f tab outside row).

  (* A single call only needs a possible finalizer for this occurrence
     and this committed value. The hook can alter the stored cause. *)
  Theorem wp_cause_transfer client get set e cast xdec dealloc w t rs err :
    commit m f src (other w) w t ->
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    exception_reads (Link ContextLink) get e -∗ cause_writes set cast xdec dealloc -∗
    quiet_drop site m f row t err (old w) -∗
    last dealloc (old w) t rs err (dropped t rs err (old w)) -∗
    own -∗ state w rs err -∗
    WP call_ptr client self {{ _, own ∗
      ∃ u, ⌜replace m f src (other w) w err u⌝ ∗ state u rs err }}.
  Proof.
    iIntros (Hcommit) "Hfn Hread Hwrite Hquiet Hlast".
    iApply (Cause.wp_transfer γ η site m tab physical (λ _, emp%I) client get set w rs err
      with "Hfn [Hread] [Hwrite Hquiet Hlast]").
    - by iApply (wp_cause_context with "Hread").
    - iIntros (v). by iApply (wp_PyException_SetCause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hcommit with "Hwrite Hquiet Hlast").
  Qed.
End Transfer.
