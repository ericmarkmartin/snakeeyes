From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership GraphTransition.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Reference HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionSuppression
  ExceptionSlotState ExceptionSlotRead.

Section Cause.
  Context {W : Type} `{Countable Id, !refinedcG Σ}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation get w := (linked m Cause w src).
  Local Notation other w := (linked m ContextLink w src).

  (* The context is a distinct, fixed field with its own counted
     occurrence. Both pointers may alias each other or the owner. *)
  Definition fixed_context w :=
    ∀ x, other w = Some x -> x ∈ extra_edges (baseline site).

  Definition cause_row w :=
    (slot_cell site (Link Cause) tab (get w) ∗ suppression_byte self (suppressed m w src) ∗
     slot_cell site (Link ContextLink) tab (other w) ∗ ⌜fixed_context w⌝)%I.

  Lemma cause_context_live w :
    fixed_context w -> heap_closed (ContextEdge.heap site (get w)) ->
    available (ContextEdge.heap site (get w)) (other w).
  Proof.
    intros Hfixed Hclosed. destruct (other w) as [x|] eqn:Hx; last done.
    specialize (Hfixed x Hx). apply (proj1 (Hclosed _ _ (present site _))).
    right. right. left. destruct (get w); [by right|done].
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Local Notation physical := (slot_physical site m (Link Cause) tab outside cause_row).
  Local Notation current := (ExceptionSlot.state γ η site m (Link Cause) physical).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).

  Theorem wp_PyException_GetCause api e w rs err :
    exception_reads (Link Cause) api e -∗
    reading γ η site m (Link Cause) tab physical (λ _, emp%I) api w rs err.
  Proof.
    iIntros "Hapi". iApply (wp_slot_read γ η site m (Link Cause) tab outside cause_row api e w rs err
      ltac:(discriminate) with "Hapi []").
    iIntros "[$ Hrest]". by iIntros "$".
  Qed.

  Theorem wp_cause_context api e w rs err :
    exception_reads (Link ContextLink) api e -∗ own self src -∗ current w rs err -∗
    WP call_ptr api self {{ v, own self src ∗ optional_ref own (other w) v ∗
      current w (register rs (other w)) err }}.
  Proof.
    iIntros "Hapi Hself Hw".
    iAssert (⌜fixed_context w⌝)%I as %Hfixed.
    { by iDestruct "Hw" as "(_ & (_ & _ & _ & $) & _)". }
    iApply (wp_row_read γ η site m (Link Cause) tab outside cause_row
      (Link ContextLink) (other w) api e w rs err ltac:(discriminate)
      (cause_context_live w Hfixed) with "Hapi [] Hself Hw").
    iIntros "(Hcause & Hbyte & $ & _) Hslot". by iFrame.
  Qed.
End Cause.
