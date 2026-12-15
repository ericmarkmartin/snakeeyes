From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Mutation.
From SnakeEyes.Iris Require Import Contract CollectionCall.
Require SnakeEyes.Iris.Mutation.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Status Reference Binding ObjectCall Keyed CollectionCall.

Section Mutation.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Variable writes : write_model World Object Exception.

  Definition set_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p k q obj key value w, ⌜write_allowed writes kind w obj key⌝ -∗
      receiver p obj -∗ receiver k key -∗ receiver q value -∗ runtime w None -∗
      WP call_three api p (val_of_loc k) q {{ v, receiver p obj ∗ receiver k key ∗ receiver q value ∗
        status_post runtime (write_call writes kind obj key (Some value) w) v }})%I.

  Definition delete_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p k obj key w, ⌜write_allowed writes kind w obj key⌝ -∗
      receiver p obj -∗ receiver k key -∗ runtime w None -∗
      WP call_pair api p k {{ v, receiver p obj ∗ receiver k key ∗
        status_post runtime (write_call writes kind obj key None w) v }})%I.

  Variable arrays : array_model World Object Exception.
  Variable sort_effect : Object -> World -> api_result unit Exception -> World -> Prop.

  Definition append_spec (api : loc) : iProp Σ :=
    (□ ∀ p q obj value items w, ⌜contents arrays ListPayload w obj = Some items⌝ -∗
      receiver p obj -∗ receiver q value -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p obj ∗ receiver q value ∗
        status_post runtime (append_call arrays obj items w value) v }})%I.

  Definition order_spec op (api : loc) : iProp Σ :=
    (□ ∀ p obj items w, ⌜contents arrays ListPayload w obj = Some items⌝ -∗
      receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗
        status_post runtime (order_call arrays sort_effect op obj items w) v }})%I.

  Variable tables : table_model World Object Exception.

  Definition key_post action p q obj key w v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜key_call tables action obj key w out after⌝ ∗ int_result runtime bool_code out after v)%I.

  Definition key_spec action (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜table_allowed tables action w obj⌝ -∗
      receiver p obj -∗ receiver q key -∗ runtime w None -∗
      WP call_pair api p q {{ key_post action p q obj key w }})%I.

  Definition set_add_spec (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜mutable_set tables w obj⌝ -∗
      receiver p obj -∗ receiver q key -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p obj ∗ receiver q key ∗
        status_post runtime (add_key tables obj key w) v }})%I.

  Definition set_clear_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w, ⌜mutable_set tables w obj⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
        ∃ after, ⌜empty_set tables obj w after⌝ ∗ runtime after None }})%I.

  Definition set_pop_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w, ⌜mutable_set tables w obj⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗ ∃ out after,
        ⌜pop_key tables obj w out after⌝ ∗ new_ref_result runtime owned_ref out after v }})%I.

  Theorem set_spec_equiv kind api :
    set_spec kind api ⊣⊢ Iris.Mutation.set_spec runtime receiver writes kind
      (int_binding status_code (assign_expr api)).
  Proof.
    exact (assign_equiv runtime receiver receiver (write_allowed writes kind)
      (λ x k y, write_call writes kind x k (Some y)) api).
  Qed.

  Theorem delete_spec_equiv kind api :
    delete_spec kind api ⊣⊢ Iris.Mutation.delete_spec runtime receiver writes kind
      (int_binding status_code (key_expr api)).
  Proof.
    exact (int_keyed_equiv runtime receiver receiver (write_allowed writes kind)
      (λ x k, write_call writes kind x k None) status_code api).
  Qed.

  Theorem append_spec_equiv api :
    append_spec api ⊣⊢ Iris.Mutation.append_spec runtime receiver arrays
      (int_binding status_code (key_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q x y items w Hitems) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p q x y items w with "[//] Hp Hq Hw") as "H".
    - rewrite -int_effect_equiv. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -int_effect_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Theorem order_spec_equiv op api :
    order_spec op api ⊣⊢ Iris.Mutation.order_spec runtime receiver arrays sort_effect op
      (int_binding status_code (call_ptr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p x items w Hitems) "Hp Hw";
      iPoseProof ("Hapi" $! p x items w with "[//] Hp Hw") as "H".
    - by rewrite -int_effect_equiv.
    - by iEval (rewrite -int_effect_equiv) in "H".
  Qed.

  Theorem key_spec_equiv action api :
    key_spec action api ⊣⊢ Iris.Mutation.key_spec runtime receiver tables action
      (int_binding bool_code (key_expr api)).
  Proof.
    exact (int_keyed_equiv runtime receiver receiver (λ w x _, table_allowed tables action w x)
      (key_call tables action) bool_code api).
  Qed.

  Theorem set_add_spec_equiv api :
    set_add_spec api ⊣⊢ Iris.Mutation.set_add_spec runtime receiver tables
      (int_binding status_code (key_expr api)).
  Proof.
    exact (int_keyed_equiv runtime receiver receiver (λ w x _, mutable_set tables w x)
      (add_key tables) status_code api).
  Qed.

  Definition clear_entry api : binding Σ loc unit :=
    caesium_binding (call_ptr api) (λ v _, val_to_Z v i32 = Some 0).

  Theorem set_clear_spec_equiv api :
    set_clear_spec api ⊣⊢ Iris.Mutation.set_clear_spec runtime receiver tables (clear_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p x w Hset) "Hp Hw";
      iApply (wp_wand with "(Hapi [//] Hp Hw)"); iIntros (v) "H".
    - iDestruct "H" as "(Hp & Hv & H)". iExists tt. by iFrame.
    - iDestruct "H" as ([]) "($ & $ & $)".
  Qed.

  Theorem set_pop_spec_equiv api :
    set_pop_spec api ⊣⊢ Iris.Mutation.set_pop_spec runtime receiver tables
      (object_binding owned_ref (call_ptr api)).
  Proof.
    exact (collection_spec_equiv runtime receiver owned_ref (mutable_set tables)
      (pop_key tables) api).
  Qed.

  Lemma wp_append_call api p q x y items w :
    contents arrays ListPayload w x = Some items ->
    append_spec api -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p x ∗ receiver q y ∗
      status_post runtime (Iris.Mutation.appended arrays x y items w) v }}.
  Proof.
    iIntros (Hitems) "Hapi Hp Hq Hw". iEval (rewrite append_spec_equiv) in "Hapi".
    iPoseProof (Iris.Mutation.run_append runtime receiver arrays
      (int_binding status_code (key_expr api)) p q x y items w Hitems
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "($ & $ & H)". iDestruct "H" as (after Hout) "Hw".
    iExists out, after. rewrite int_result_equiv. by iFrame.
  Qed.

  Lemma wp_clear_pop clear pop p x w :
    mutable_set tables w x ->
    (∀ mid, empty_set tables x w mid -> mutable_set tables mid x) ->
    set_clear_spec clear -∗ set_pop_spec pop -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr clear p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      WP call_ptr pop p {{ result, receiver p x ∗
        object_post runtime owned_ref (cleared (pop_key tables) (empty_set tables) x w) result }} }}.
  Proof.
    iIntros (Hset Hstable) "Hclear Hpop Hp Hw".
    iEval (rewrite set_clear_spec_equiv) in "Hclear".
    iEval (rewrite set_pop_spec_equiv) in "Hpop".
    iPoseProof (wp_after_clear runtime receiver owned_ref (mutable_set tables) (pop_key tables)
      (mutable_set tables) (empty_set tables) (clear_entry clear) pop p x w Hset Hstable
      with "Hclear Hpop Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as ([]) "[$ $]".
  Qed.
End Mutation.
