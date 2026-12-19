From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredRoots
  RegisteredContext.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Reference HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import ExceptionFieldCell ReferenceCounts ReleaseCounts
  ExceptionContextCounts.

Section Slots.
  Context {W : Type} `{Countable Id, !refinedcG Σ}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : field.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Variable row : W -> iProp Σ.
  Local Notation ptr := (address tab).
  Local Notation graph := (ContextEdge.heap site).
  Local Notation get := (Iris.ExceptionSlot.value site m f).

  Definition slot_cell value :=
    (∃ raw, ⌜val_to_loc raw = Some (location tab value)⌝ ∗
      exception_cell (ptr (owner site)) f raw)%I.

  (* The chosen edge varies with the world. Other references in the
     baseline remain fixed. The row may carry the suppression byte or
     other fields which a particular implementation needs to expose. *)
  Definition slot_physical w rs err :=
    (row w ∗ physical_counts ptr (λ _, outside) (graph (get w)) (with_indicator rs err) ∗
      upper_words ptr (graph (get w)))%I.

  Lemma slot_swap w t rs err new :
    get t = new ->
    physical_counts ptr (λ _, outside) (graph (get w)) (with_indicator (register rs new) err) -∗
    upper_words ptr (graph (get w)) -∗ row t -∗
    slot_physical t (register rs (get w)) err.
  Proof.
    intros <-. rewrite /slot_physical !register_indicator.
    iIntros "Hlow Hhigh $". by iApply (exchange_counts with "Hlow Hhigh").
  Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).
  Local Notation held := (accepted_ref (root γ)).

  Lemma slot_optional value v :
    optional_ref own value v ⊣⊢ ⌜val_to_loc v = Some (location tab value)⌝ ∗ held value.
  Proof.
    destruct value as [x|].
    - iSplit.
      + iDestruct 1 as (p [Hv _]) "(-> & $ & _)". done.
      + iIntros "[%Hv Hx]". iExists (ptr x). iSplit.
        * iPureIntro. split; first done. apply nonnull.
        * by iFrame.
    - by rewrite /optional_ref /accepted_ref right_id.
  Qed.

  Context `{!ghost_varG Σ (W * option Id)}.
  Variable η : gname.
  Local Notation current := (ExceptionSlot.state γ η site m f slot_physical).

  Lemma slot_installed w t rs err new :
    get t = new ->
    held new -∗ storage γ η site get w (register rs new) err -∗
    physical_counts ptr (λ _, outside) (graph (get w)) (with_indicator (register rs new) err) -∗
    upper_words ptr (graph (get w)) -∗ row t ==∗
    held (get w) ∗ current t (register rs (get w)) err.
  Proof.
    iIntros (Ht) "Hnew Hs Hlow Hhigh Hrow".
    iMod (RegisteredContext.exchange γ η site get w t rs err new Ht with "Hs Hnew") as "[Hs $]".
    iModIntro. iFrame "Hs". by iApply (slot_swap _ _ _ _ _ Ht with "Hlow Hhigh Hrow").
  Qed.
End Slots.
