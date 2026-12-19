From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.ContextField.
From SnakeEyes.CAPI Require Import Unary Reference HandleTable HandleDrop ContextField.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionContextState
  ExceptionContextRead ExceptionContextWrite ExceptionContextGuard.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof SnakeEyes.Examples.Fields.Counted.

Section Clients.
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
  Local Notation receiver := (own self src).

  Lemma wp_context_fetch fetch api e w rs err :
    fntbl_entry fetch (impl_client_context api) -∗
    exception_reads (Link ContextLink) api e -∗ receiver -∗ current w rs err -∗
    WP call_ptr fetch self {{ v, receiver ∗ optional_ref own (get w) v ∗
      current w (register rs (get w)) err }}.
  Proof.
    iIntros "Hfn Hread Hself Hw".
    iPoseProof (wp_PyException_GetContext γ η site m tab outside _ _ _ _ _ with "Hread") as "Hget".
    by iApply (Counted.wp_read with "Hfn Hget Hself Hw").
  Qed.

  (* Feed the exact result of the getter straight into the setter.
     Reinstalling that same edge excludes a last decrement under all
     alias patterns. The original logical world and roots return. *)
  Theorem wp_context_assign_back fetch put reader writer e cast xdec dealloc w rs err :
    fntbl_entry fetch (impl_client_context reader) -∗
    fntbl_entry put (impl_client_set_context writer) -∗
    exception_reads (Link ContextLink) reader e -∗ context_writes writer cast xdec dealloc -∗
    receiver -∗ current w rs err -∗
    WP call_ptr fetch self {{ v, ⌜val_to_loc v = Some (location tab (get w))⌝ ∗
      WP Call (Val put) [Val self; Val v] {{ _, receiver ∗ current w rs err }} }}.
  Proof.
    iIntros "Hfetch Hput Hread Hwrite Hself Hw".
    iPoseProof (wp_context_fetch with "Hfetch Hread Hself Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hself & Hv & Hw)".
    iSplit.
    { rewrite context_optional. by iDestruct "Hv" as "[$ _]". }
    iApply (Proof.wp_forward_link own ContextLink put writer self v (get w) with "Hput Hv").
    iIntros "Hv".
    iPoseProof (wp_context_protected site m outside γ η tab writer cast xdec dealloc
      w w rs err (get w) v eq_refl (context_reinstalled _ _ _ _ _ _)
      with "Hwrite Hv Hw") as "Hset".
    iApply (wp_wand with "Hset"). by iIntros (u) "$".
  Qed.

  Theorem wp_context_store_fetch put fetch writer reader e cast xdec dealloc w t rs err value v :
    get t = value -> context_protected site m outside (get w) t rs err ->
    fntbl_entry put (impl_client_set_context writer) -∗
    fntbl_entry fetch (impl_client_context reader) -∗
    context_writes writer cast xdec dealloc -∗ exception_reads (Link ContextLink) reader e -∗
    receiver -∗ optional_ref own value v -∗ current w (register rs value) err -∗
    WP Call (Val put) [Val self; Val v] {{ _,
      WP call_ptr fetch self {{ u, receiver ∗ optional_ref own value u ∗
        current t (register rs value) err }} }}.
  Proof.
    iIntros (Ht Hprotected) "Hput Hfetch Hwrite Hread Hself Hv Hw".
    iApply (Proof.wp_forward_link own ContextLink put writer self v value with "Hput Hv").
    iIntros "Hv".
    iPoseProof (wp_context_protected site m outside γ η tab _ _ _ _ _ _ _ _ _ _
      Ht Hprotected with "Hwrite Hv Hw") as "Hset".
    iApply (wp_wand with "Hset"). iIntros (u) "Hw".
    rewrite -Ht. by iApply (wp_context_fetch with "Hfetch Hread Hself Hw").
  Qed.
End Clients.
