From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dispatch Number.
From SnakeEyes.CAPI Require Import Unary Reference.

Section Number.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable lookup : unary_number -> World -> Object -> option Slot.
  Variable unsupported : unary_number -> Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World -> api_result Object Exception -> World -> Prop.

  Definition number_post op p o w v : iProp Σ :=
    (receiver p o ∗ ∃ out after,
      ⌜slot_call (lookup op) (unsupported op) invoke o w out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition number_spec op (api : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗ WP call_ptr api p {{ number_post op p o w }})%I.

  (* Supply the handler's contract for an exact int or a known extension.
     Even built-in arithmetic can fail, e.g. due to allocation. *)
  Lemma wp_integer_unary (payload : World -> Object -> option Z) op api p o w s n :
    lookup op w o = Some s ->
    payload w o = Some n ->
    (forall result after x, payload w o = Some x ->
       invoke s o w (Returned result) after -> payload after result = Some (integer_unary op x)) ->
    number_spec op api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p o ∗ ∃ out after,
      ⌜match out with
       | Returned result => payload after result = Some (integer_unary op n)
       | Raised _ => True end⌝ ∗ new_ref_result runtime owned_ref out after v }}.
  Proof.
    iIntros (Hs Hn Hhandler) "#Hapi Hp Hw".
    iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (out after Hcall) "Hresult".
    iExists out, after. iFrame. iPureIntro.
    destruct out; last done. eapply Hhandler; first exact Hn.
    eapply known_slot; eauto.
  Qed.
End Number.

Section Hash.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.
  Variable lookup : World -> Object -> option Slot.
  Variable unhashable : Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World ->
    api_result (hash_value (max_int ssize_t)) Exception -> World -> Prop.

  Definition hash_post p o w v : iProp Σ :=
    (receiver p o ∗ ∃ out after,
      ⌜slot_call lookup unhashable invoke o w out after⌝ ∗
      let '(r, err) := encode_result hash_Z (-1) out in
      ⌜val_to_Z v ssize_t = Some r⌝ ∗ runtime after err)%I.

  Definition hash_spec (api : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗ WP call_ptr api p {{ hash_post p o w }})%I.

  Definition unhashable_post p o w v : iProp Σ :=
    (⌜val_to_Z v ssize_t = Some (-1)⌝ ∗ receiver p o ∗
      ∃ e after, ⌜unhashable o w e after⌝ ∗ runtime after (Some e))%I.

  Definition hash_not_implemented_spec (api : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
      WP call_ptr api p {{ unhashable_post p o w }})%I.

  Lemma wp_missing_hash api p o w :
    lookup w o = None ->
    hash_spec api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr api p {{ unhashable_post p o w }}.
  Proof.
    iIntros (Hnone) "#Hapi Hp Hw".
    iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "[Hp Hpost]".
    iDestruct "Hpost" as (out after Hcall) "Hresult".
    destruct (missing_slot Hnone Hcall) as (e & -> & He).
    iDestruct "Hresult" as "[Hr Hw]". iFrame "Hr Hp". iExists e, after. by iFrame.
  Qed.
End Hash.
