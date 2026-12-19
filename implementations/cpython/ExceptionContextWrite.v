From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership RegisteredContext ContextField.
From SnakeEyes.CAPI Require Import Reference HandleTable ContextField.
From SnakeEyes.CPython Require Import DropContinuation ExceptionFieldsCode ExceptionFieldAssign
  ExceptionContextState ExceptionContextDrop.

Section Write.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation physical := (context_physical site m tab outside).
  Local Notation current := (ContextField.state γ η site m physical).
  Local Notation own := (ContextField.owned γ tab (λ _, emp%I)).
  Local Notation writer := (ContextField.writing γ η site m tab physical (λ _, emp%I)).
  Local Notation last := (context_final γ η site m tab outside).

  Definition context_writes api cast xdec dealloc :=
    (fntbl_entry api (impl_PyException_SetContext xdec cast) ∗
     fntbl_entry cast impl__PyBaseExceptionObject_cast ∗ xdecref_entries xdec dealloc)%I.

  (* The ghost and physical transfers happen after the actual pointer
     store and before Py_XDECREF. No callback runs between these steps. *)
  Lemma wp_context_commit api cast xdec dealloc w t rs err new v (Q : iProp Σ) :
    get t = new ->
    context_writes api cast xdec dealloc -∗ optional_ref own new v -∗
    current w (register rs new) err -∗
    (last dealloc (get w) t rs err Q ∧ (current t rs err -∗ Q)) -∗
    WP Call (Val api) [Val self; Val v] {{ _, Q }}.
  Proof.
    iIntros (Ht) "(Hapi & Hcast & Hdrop) Hv [Hs (Hslot & Hlow & Hhigh)] Hnext".
    iEval (rewrite context_optional) in "Hv". iDestruct "Hv" as "[%Hv Hnew]".
    iDestruct "Hslot" as (raw Hraw) "Hcell".
    iApply (wp_exception_assignment None api cast xdec self v _ (ex_intro _ _ Hv)
      with "Hapi Hcast").
    rewrite /assignment_step /=. iExists raw. iFrame "Hcell". iIntros "Hcell".
    iMod (RegisteredContext.exchange γ η site get w t rs err new Ht with "Hs Hnew")
      as "[Hs Hold]".
    iDestruct (context_swap _ _ _ _ _ _ _ _ _ _ Ht Hv with "Hlow Hhigh Hcell") as "Hphysical".
    by iApply (wp_context_drop _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hraw
      with "Hdrop Hold [$Hs $Hphysical] Hnext").
  Qed.

  Definition context_released w rs err old :=
    (∃ after, ⌜clear_effect (release_field m err) old w after⌝ ∗ current after rs err)%I.

  Theorem wp_PyException_SetContext api cast xdec dealloc w t rs err new v :
    commit m (Link ContextLink) src new w t ->
    clear_effect (release_field m err) (get w) t t ->
    context_writes api cast xdec dealloc -∗
    last dealloc (get w) t rs err (context_released t rs err (get w)) -∗
    writer api w rs err new v.
  Proof.
    iIntros (Hcommit Hsurvive) "Hapi Hlast Hself Hv Hw".
    have Ht : get t = new := proj1 (proj2 Hcommit).
    iPoseProof (wp_context_commit api cast xdec dealloc w t rs err new v
      (context_released t rs err (get w)) Ht with "Hapi Hv Hw [Hlast]") as "Hrun".
    { iSplit; first done. iIntros "Hw". iExists t. by iFrame. }
    iApply (wp_wand with "Hrun"). iIntros (u) "Hout".
    iDestruct "Hout" as (after Hdrop) "Hw".
    iFrame "Hself". iExists after. iFrame. iPureIntro. by exists t.
  Qed.
End Write.
