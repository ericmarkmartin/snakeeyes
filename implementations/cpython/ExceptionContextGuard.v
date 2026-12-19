From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership CountedGraph.
Require SnakeEyes.Iris.ContextField.
From SnakeEyes.CAPI Require Import Reference HandleTable ContextField.
From SnakeEyes.CPython Require Import ReferenceCounts ExceptionContextState ExceptionContextDrop
  ExceptionContextWrite ExceptionSlotGuard.

Section Guard.
  Context {W : Type} `{Countable Id}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable outside : Id -> nat.
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation graph w := (ContextEdge.heap site (get w)).

  (* Check reachability after installing the new edge. The old field
     may be the sole incoming edge before the store. The exception
     indicator and every remaining caller root count independently. *)
  Definition context_protected value t rs err :=
    ∀ x, value = Some x -> x ∈ with_indicator rs err ∨
      (0 < external_count (λ _, outside) (graph t) x)%nat.

  Lemma context_reinstalled w rs err : context_protected (get w) w rs err.
  Proof.
    apply (slot_reinstalled site m (Link ContextLink) outside).
  Qed.

  Context `{!refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table Id.
  Local Notation physical := (context_physical site m tab outside).
  Local Notation current := (ContextField.state γ η site m physical).
  Local Notation own := (ContextField.owned γ tab (λ _, emp%I)).

  Lemma context_no_final dealloc value t rs err Q :
    context_protected value t rs err ->
    ⊢ context_final γ η site m tab outside dealloc value t rs err Q.
  Proof.
    apply (slot_no_final site m (Link ContextLink) outside γ η tab
      (λ u, context_slot site tab (get u))).
  Qed.

  (* A protected context gives an exact one-shot result. No global
     assumption about every replacement or finalizer is needed. *)
  Theorem wp_context_protected api cast xdec dealloc w t rs err new v :
    get t = new -> context_protected (get w) t rs err ->
    context_writes api cast xdec dealloc -∗ optional_ref own new v -∗
    current w (register rs new) err -∗
    WP Call (Val api) [Val (address tab (owner site)); Val v] {{ _, current t rs err }}.
  Proof.
    iIntros (Ht Hguard) "Hapi Hv Hw".
    iApply (wp_context_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht with "Hapi Hv Hw").
    iSplit; last by iIntros "$". by iApply context_no_final.
  Qed.
End Guard.
