From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception Errors ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership ContextField.
From SnakeEyes.CAPI Require Import Reference HandleTable ExceptionFields ContextField.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionContextState
  ExceptionContextRead ExceptionContextDrop ExceptionContextWrite.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Counted.

Section API.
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
  Local Notation runtime := (ContextField.visible γ η site m physical).
  Local Notation receiver := (ContextField.receiver γ site tab (λ _, emp%I)).
  Local Notation own := (ContextField.owned γ tab (λ _, emp%I)).
  Local Notation field := (Link ContextLink).

  Theorem wp_client_get_context client api e :
    identifies site m ->
    fntbl_entry client (impl_client_context api) -∗ exception_reads field api e -∗
    getter_spec m runtime receiver own field client.
  Proof.
    iIntros (Hid) "Hfn Hread".
    iApply (getter_api with "[Hfn Hread]"); first done.
    iApply (Counted.wp_getter with "Hfn"). by iApply (context_getter with "Hread").
  Qed.

  Variable write : W -> option Id -> W.

  (* Only the branch that actually calls the deallocator needs this
     premise. On return the registered world may have changed again. *)
  Definition context_finalizer dealloc :=
    (□ ∀ w value rs err, ⌜instance_of (view m) w (owner site) = Some (owner site)⌝ -∗
      context_final γ η site m tab outside dealloc (get w) (write w value) rs err
        (context_released γ η site m tab outside (write w value) rs err (get w)))%I.

  Theorem context_setter api cast xdec dealloc :
    commits site m write -> (∀ err x t, release_field m err x t t) ->
    context_writes api cast xdec dealloc -∗ context_finalizer dealloc -∗
    ContextField.setter γ η site m tab physical (λ _, emp%I) api.
  Proof.
    intros Hcommit Hrelease. iIntros "#Hapi #Hfinal !>" (w rs err value v Hw).
    iApply (wp_PyException_SetContext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Hcommit w value Hw) with "Hapi").
    - destruct (get w); [apply Hrelease|done].
    - by iApply ("Hfinal" with "[]").
  Qed.

  Theorem wp_client_set_context client api cast xdec dealloc :
    identifies site m -> commits site m write -> (∀ err x t, release_field m err x t t) ->
    fntbl_entry client (impl_client_set_context api) -∗
    context_writes api cast xdec dealloc -∗ context_finalizer dealloc -∗
    set_link_spec m runtime receiver own ContextLink client.
  Proof.
    iIntros (Hid Hcommit Hrelease) "Hfn Hapi Hfinal".
    iApply (setter_api with "[Hfn Hapi Hfinal]"); first done.
    iApply (Counted.wp_setter with "Hfn").
    by iApply (context_setter with "Hapi Hfinal").
  Qed.
End API.
