From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredRoots
  RegisteredContext ContextField.
From SnakeEyes.CAPI Require Import Reference HandleTable HandleDrop ContextField.
From SnakeEyes.CPython Require Import ExceptionFieldCell ReferenceCounts ReleaseCounts
  ExceptionContextCounts ExceptionSlotState.

Section Storage.
  Context {W : Type} `{Countable Id, !refinedcG Σ}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation ptr := (address tab).
  Local Notation graph := (ContextEdge.heap site).
  Local Notation get := (Iris.ContextField.context site m).

  Definition context_slot value :=
    (∃ raw, ⌜val_to_loc raw = Some (location tab value)⌝ ∗
      exception_cell (ptr (owner site)) (Link ContextLink) raw)%I.

  (* Root counts include the pending exception. Each context occurrence
     instead contributes through the record of its source. Keep both
     halves of the reference word for possible decrements. *)
  Definition context_physical w rs err :=
    (context_slot (get w) ∗
     physical_counts ptr (λ _, outside) (graph (get w)) (with_indicator rs err) ∗
     upper_words ptr (graph (get w)))%I.

  Lemma context_swap w t rs err new v :
    get t = new -> val_to_loc v = Some (location tab new) ->
    physical_counts ptr (λ _, outside) (graph (get w)) (with_indicator (register rs new) err) -∗
    upper_words ptr (graph (get w)) -∗
    exception_cell (ptr (owner site)) (Link ContextLink) v -∗
    context_physical t (register rs (get w)) err.
  Proof.
    intros Ht Hv. iIntros "Hlow Hhigh Hnew".
    iApply (slot_swap site m (Link ContextLink) tab outside (λ u, context_slot (get u))
      w t rs err new Ht with "Hlow Hhigh").
    rewrite Ht. iExists v. by iFrame.
  Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Local Notation own := (ContextField.owned γ tab (λ _, emp%I)).
  Local Notation held := (accepted_ref (root γ)).

  Lemma context_optional value v :
    optional_ref own value v ⊣⊢ ⌜val_to_loc v = Some (location tab value)⌝ ∗ held value.
  Proof. apply slot_optional. Qed.
End Storage.
