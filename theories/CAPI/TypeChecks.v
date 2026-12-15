From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls TypeChecks.
From SnakeEyes.Iris Require Import Contract ObjectCall Temporary.
Require SnakeEyes.Iris.TypeChecks.
From SnakeEyes.CAPI Require Import Unary Binary Calls Status Reference Binding ObjectCall Keyed
  CollectionCall WithTemporary.

Section TypeChecks.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : call_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Theorem test_spec_equiv kind api :
    test_spec model runtime receiver kind api ⊣⊢
    Iris.TypeChecks.test_spec model runtime receiver kind (int_binding bool_code (key_expr api)).
  Proof.
    rewrite /Iris.TypeChecks.test_spec -int_keyed_equiv. iSplit.
    - iIntros "#H !>" (p q x cls w _) "Hp Hq Hw". by iApply ("H" with "Hp Hq Hw").
    - iIntros "#H !>" (p q x cls w) "Hp Hq Hw". by iApply ("H" with "[//] Hp Hq Hw").
  Qed.

  Theorem subtype_spec_equiv api :
    subtype_spec model runtime receiver api ⊣⊢ Iris.TypeChecks.subtype_spec model runtime receiver
      (caesium_binding (key_expr api) (λ v b, val_to_Z v i32 = Some (bool_code b))).
  Proof.
    iSplit; iIntros "#H !>" (p q x y w Hx Hy) "Hp Hq Hw";
      iPoseProof ("H" $! p q x y w with "[//] [//] Hp Hq Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hpost".
    - iDestruct "Hpost" as "(Hp & Hq & %Hv & Hw)". iExists (subtype model w x y). by iFrame.
    - iDestruct "Hpost" as (b Hv) "($ & $ & -> & $)". done.
  Qed.

  Theorem flags_spec_equiv api :
    flags_spec model runtime receiver api ⊣⊢ Iris.TypeChecks.flags_spec model runtime receiver
      (caesium_binding (call_ptr api) (λ v z, val_to_Z v u64 = Some z)).
  Proof.
    iSplit; iIntros "#H !>" (p x w Hx) "Hp Hw";
      iPoseProof ("H" $! p x w with "[//] Hp Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hpost".
    - iDestruct "Hpost" as "(Hp & %Hv & Hw)". iExists (flags model w x). by iFrame.
    - iDestruct "Hpost" as (z Hv) "($ & -> & $)". done.
  Qed.

  Theorem field_spec_equiv field api :
    field_spec model runtime receiver owned_ref field api ⊣⊢
    Iris.TypeChecks.field_spec model runtime receiver field (object_binding owned_ref (call_ptr api)).
  Proof.
    exact (collection_spec_equiv runtime receiver owned_ref (is_type model) (field_call model field) api).
  Qed.

  Variable release_type : O -> option E -> W -> W -> Prop.

  Lemma wp_inspect_calls client make get drop field p x w :
    fntbl_entry client (with_temporary make get drop) -∗
    type_spec model runtime receiver owned_ref make -∗
    field_spec model runtime receiver owned_ref field get -∗
    decref_spec runtime owned_ref release_type drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      object_post runtime owned_ref (inspect_type model release_type field x w) v }}.
  Proof.
    rewrite type_spec_equiv field_spec_equiv decref_spec_equiv.
    iIntros "Hfn Hmake Hget Hdrop Hloan Hp Hw".
    iPoseProof (Iris.TypeChecks.run_inspect_type model runtime receiver owned_ref
      pointer_value wp_if_precond release_type (projected_binding (call_ptr make) id)
      (projected_binding (call_ptr get) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      field p x w with "Hmake Hget Hdrop Hloan Hp Hw") as "H".
    iPoseProof (wp_with_temporary client make get drop p
      (Iris.TypeChecks.inspect_post model runtime receiver owned_ref pointer_value release_type
        field p x w) with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End TypeChecks.

Section Routes.
  Context `{!refinedcG Σ} {W O E : Type} `{!EqDecision O}.
  Variable m : check_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Lemma wp_exact_instance api p q x cls w :
    actual_type (base m) w x = cls ->
    test_spec (tested_calls m) runtime receiver InstanceTest api -∗
    receiver p x -∗ receiver q cls -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗
      receiver p x ∗ receiver q cls ∗ runtime w None }}.
  Proof.
    intros Hcls. rewrite test_spec_equiv. iIntros "Hapi Hp Hq Hw".
    iPoseProof (Iris.TypeChecks.run_exact_instance m runtime receiver
      (int_binding bool_code (key_expr api)) p q x cls w Hcls with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv ->) "($ & $ & $)". done.
  Qed.

  Lemma wp_plain_subclass api p q x cls w :
    actual_type (base m) w cls = metatype m -> is_type (base m) w x ->
    test_spec (tested_calls m) runtime receiver SubclassTest api -∗
    receiver p x -∗ receiver q cls -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v i32 = Some (bool_code (subtype (base m) w x cls))⌝ ∗
      receiver p x ∗ receiver q cls ∗ runtime w None }}.
  Proof.
    intros Hmeta Hx. rewrite test_spec_equiv. iIntros "Hapi Hp Hq Hw".
    iPoseProof (Iris.TypeChecks.run_plain_subclass m runtime receiver
      (int_binding bool_code (key_expr api)) p q x cls w Hmeta Hx with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv ->) "($ & $ & $)". done.
  Qed.
End Routes.
