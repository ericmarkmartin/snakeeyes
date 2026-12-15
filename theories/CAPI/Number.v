From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dispatch Number.
From SnakeEyes.Iris Require Import Contract Number.
From SnakeEyes.CAPI Require Import Unary Reference Binding ObjectCall.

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

  Theorem number_spec_equiv op api :
    number_spec op api ⊣⊢ generic_number_spec runtime receiver lookup unsupported invoke op
      (object_binding owned_ref (call_ptr api)).
  Proof. apply object_call_equiv. Qed.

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
    iIntros (Hs Hn Hhandler) "Hapi Hp Hw". iEval (rewrite number_spec_equiv) in "Hapi".
    iPoseProof (run_integer_unary runtime receiver lookup unsupported invoke payload op
      (object_binding owned_ref (call_ptr api)) p o w s n Hs Hn Hhandler
      with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iDestruct "Hv" as (out) "(Href & $ & Hpost)".
    iDestruct "Hpost" as (after Hafter) "Hw".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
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

  Definition hash_binding (api : loc) : binding Σ loc (api_result (hash_value (max_int ssize_t)) Exception) :=
    caesium_binding (call_ptr api)
      (λ v out, val_to_Z v ssize_t = Some (encode_result hash_Z (-1) out).1).

  Theorem hash_spec_equiv api :
    hash_spec api ⊣⊢ generic_hash_spec (max_int ssize_t) runtime receiver lookup unhashable invoke
                                       (hash_binding api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p o w) "Hp Hw";
      iPoseProof ("Hapi" with "Hp Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hv".
    - iDestruct "Hv" as "[Hp Hpost]". iDestruct "Hpost" as (out after Hcall) "Hresult".
      iExists out. destruct out; iDestruct "Hresult" as "[$ Hw]"; iExists after; by iFrame.
    - iDestruct "Hv" as (out Hr) "Hpost".
      iDestruct "Hpost" as (after Hcall) "[$ Hw]". iExists out, after. destruct out; by iFrame.
  Qed.

  Definition unhashable_post p o w v : iProp Σ :=
    (⌜val_to_Z v ssize_t = Some (-1)⌝ ∗ receiver p o ∗
      ∃ e after, ⌜unhashable o w e after⌝ ∗ runtime after (Some e))%I.

  Definition hash_not_implemented_spec (api : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
      WP call_ptr api p {{ unhashable_post p o w }})%I.

  Lemma unhashable_call_equiv api p o w :
    WP call_ptr api p {{ unhashable_post p o w }} ⊣⊢
    run (hash_binding api) p (unary_post runtime receiver (missing_action unhashable) p o w).
  Proof.
    iSplit; iIntros "Hcall"; iApply (wp_wand with "Hcall"); iIntros (v) "Hv".
    - iDestruct "Hv" as "(Hr & Hp & Hpost)". iDestruct "Hpost" as (e after He) "Hw".
      iExists (Raised e). iSplit; first done. iExists after. iFrame.
      iPureIntro. by exists e.
    - iDestruct "Hv" as (out Hr) "Hpost".
      iDestruct "Hpost" as (after Hcall) "[Hp Hw]".
      destruct Hcall as (e & -> & He). iSplit; first done. iFrame "Hp".
      iExists e, after. by iFrame.
  Qed.

  Theorem hash_not_implemented_spec_equiv api :
    hash_not_implemented_spec api ⊣⊢
    unary_spec runtime receiver (missing_action unhashable) (hash_binding api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p o w) "Hp Hw".
    - rewrite -unhashable_call_equiv. iApply ("Hapi" with "Hp Hw").
    - rewrite unhashable_call_equiv. iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_missing_hash api p o w :
    lookup w o = None ->
    hash_spec api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr api p {{ unhashable_post p o w }}.
  Proof.
    iIntros (Hnone) "Hapi Hp Hw". iEval (rewrite hash_spec_equiv) in "Hapi".
    rewrite unhashable_call_equiv. iApply (run_missing_hash with "Hapi Hp Hw"). done.
  Qed.
End Hash.
