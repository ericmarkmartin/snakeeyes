From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredContext
  RegisteredRoots RegisteredAlias.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import Retain ReferenceCounts ReleaseCounts
  ExceptionFieldCell ExceptionFieldPromote ExceptionSlotState ExceptionSlotRead.

Section Pointer.
  Context {W : Type} `{Countable Id, !refinedcG Σ}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : field.
  Variable tab : table Id.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab).
  Local Notation get := (Iris.ExceptionSlot.value site m f).
  Local Notation graph w := (ContextEdge.heap site (get w)).

  Definition pointer_row w := slot_cell site f tab (get w).

  Lemma pointer_required w : required_field f = true -> is_Some (get w).
  Proof. destruct f; first by eexists. all: discriminate. Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : Id -> nat.
  Local Notation counts w rs err :=
    (physical_counts ptr (λ _, outside) (graph w) (with_indicator rs err)).
  Local Notation physical := (slot_physical site m f tab outside pointer_row).
  Local Notation current := (ExceptionSlot.state γ η site m f physical).
  Local Notation store := (storage γ η site get).
  Local Notation own x := (ExceptionSlot.owned γ tab (λ _, emp%I) (ptr x) x).

  Theorem wp_pointer_read api e w rs err :
    exception_reads f api e -∗
    reading γ η site m f tab physical (λ _, emp%I) api w rs err.
  Proof.
    iIntros "Hapi". iApply (wp_slot_read γ η site m f tab outside pointer_row
      api e w rs err (pointer_required w) with "Hapi []"). by iIntros "$ $".
  Qed.

  (* A setter takes a borrowed argument. Keep the caller's root and
     duplicate the registered occurrence only after the actual count
     increment. The field cell may already be held by Py_XSETREF. *)
  Lemma slot_borrow x w rs err :
    own x -∗ store w rs err -∗ counts w rs err -∗
    can_retain (ptr x) (own x ∗ root γ x ∗
      store w (register rs (Some x)) err ∗ counts w (register rs (Some x)) err).
  Proof.
    iIntros "(_ & Hx & _) [Hw Hd] Hlow".
    iAssert (⌜live (graph w) x⌝)%I as %Hlive.
    { iDestruct "Hw" as "[Hs _]". by iApply (root_live with "Hs Hx"). }
    iDestruct (expose_count _ _ _ _ _ Hlive with "Hlow") as (n Hn) "[Hcount Hback]".
    iExists n. iFrame "Hcount". iSplit; first done. iIntros "Hcount".
    iMod (RegisteredAlias.copy γ (graph w) η w rs err (Some x) with "Hx Hw")
      as "(Hx & Hnew & Hw)". iModIntro.
    iFrame "Hx Hnew Hw Hd". iSplit; first done. rewrite register_indicator.
    by iApply "Hback".
  Qed.

  Lemma pointer_installed w t rs err new v :
    get t = new -> val_to_loc v = Some (location tab new) ->
    accepted_ref (root γ) new -∗ store w (register rs new) err -∗
    counts w (register rs new) err -∗ upper_words ptr (graph w) -∗
    exception_cell (ptr src) f v ==∗
    accepted_ref (root γ) (get w) ∗ current t (register rs (get w)) err.
  Proof.
    iIntros (Ht Hv) "Hnew Hs Hlow Hhigh Hcell".
    iApply (slot_installed site m f tab outside pointer_row γ η w t rs err new Ht
      with "Hnew Hs Hlow Hhigh [Hcell]").
    rewrite /pointer_row Ht. iExists v. by iFrame.
  Qed.
End Pointer.
