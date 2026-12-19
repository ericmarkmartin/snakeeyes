From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge CacheProgram.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredContext.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import Headers ReferenceCounts ReleaseCounts
  ExceptionFieldCell ExceptionFieldPromote ExceptionSlotState ExceptionSlotRead
  ExceptionSlotPointer.

Section State.
  Context {W : Type} `{Countable Id, !refinedcG Σ}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation src := (owner site).
  Local Notation get w := (traceback (view m) w src).
  Local Notation graph w := (ContextEdge.heap site (get w)).
  Local Notation headers w := (class_cells ptr (graph w)).

  (* Header loans support both Py_TYPE and pointer liveness. No
     object changes its class during publication of the new edge. *)
  Definition trace_row w := (pointer_row site m Trace tab w ∗ headers w)%I.

  Lemma trace_headers w t : headers w -∗ headers t.
  Proof.
    rewrite /class_cells
      (big_sepM_delete _ (graph w) src _ (present site _))
      (big_sepM_delete _ (graph t) src _ (present site _)).
    have Heq : delete src (graph w) = delete src (graph t)
      by rewrite /ContextEdge.heap /object_heap !delete_insert_eq.
    rewrite Heq /class_cell !class_fixed. by iIntros "$".
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Local Notation physical := (slot_physical site m Trace tab outside trace_row).
  Local Notation current := (ExceptionSlot.state γ η site m Trace physical).
  Local Notation store := (storage γ η site (Iris.ExceptionSlot.value site m Trace)).
  Local Notation held := (accepted_ref (root γ)).

  Theorem wp_PyException_GetTraceback api e w rs err :
    exception_reads Trace api e -∗
    reading γ η site m Trace tab physical (λ _, emp%I) api w rs err.
  Proof.
    iIntros "Hapi". iApply (wp_slot_read γ η site m Trace tab outside trace_row
      api e w rs err ltac:(discriminate) with "Hapi []").
    iIntros "[$ Hheaders]". by iIntros "$".
  Qed.

  Lemma trace_installed w t rs new v :
    get t = new -> val_to_loc v = Some (location tab new) ->
    held new -∗ store w (register rs new) None -∗
    physical_counts ptr (λ _, outside) (graph w) (register rs new) -∗
    upper_words ptr (graph w) -∗ headers w -∗ exception_cell (ptr src) Trace v ==∗
    held (get w) ∗ current t (register rs (get w)) None.
  Proof.
    iIntros (Ht Hv) "Hnew Hs Hlow Hhigh Hheaders Hcell".
    iApply (slot_installed site m Trace tab outside trace_row γ η w t rs None new Ht
      with "Hnew Hs Hlow Hhigh [Hcell Hheaders]").
    iSplitR "Hheaders"; last by iApply trace_headers.
    rewrite /pointer_row /Iris.ExceptionSlot.value /= Ht. iExists v. by iFrame.
  Qed.
End State.
