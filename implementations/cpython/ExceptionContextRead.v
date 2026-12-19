From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership ContextField.
From SnakeEyes.CAPI Require Import Unary HandleTable HandleDrop ContextField.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionContextState.

From SnakeEyes.CPython Require Export ExceptionSlotRead.

Section Read.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation physical := (context_physical site m tab outside).
  Local Notation reader := (ContextField.reading γ η site m tab physical (λ _, emp%I)).

  Theorem wp_PyException_GetContext api e w rs err :
    exception_reads (Link ContextLink) api e -∗ reader api w rs err.
  Proof.
    iIntros "Hapi".
    iApply (wp_slot_read γ η site m (Link ContextLink) tab outside
      (λ u, context_slot site tab (get u)) api e w rs err ltac:(discriminate) with "Hapi []").
    by iIntros "$ $".
  Qed.

  Theorem context_getter api e :
    exception_reads (Link ContextLink) api e -∗
    ContextField.getter γ η site m tab physical (λ _, emp%I) api.
  Proof. iIntros "#Hread !>" (w rs err) "_". by iApply wp_PyException_GetContext. Qed.
End Read.
