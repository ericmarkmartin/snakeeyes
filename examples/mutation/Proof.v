From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Mutation.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Status Reference Mutation.
From SnakeEyes.Examples.Mutation Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable writes : write_model World Object Exception.

  Definition set_client kind :=
    match kind with
    | AttrWrite => impl_client_attr_set
    | ItemWrite => impl_client_item_set
    | DictWrite => impl_client_dict_set
    end.

  Definition delete_client kind :=
    match kind with
    | AttrWrite => impl_client_attr_delete
    | ItemWrite => impl_client_item_delete
    | DictWrite => impl_client_dict_delete
    end.

  Lemma wp_set_client kind client api p k q obj key value w :
    write_allowed writes kind w obj key ->
    fntbl_entry client (set_client kind api) -∗ set_spec runtime receiver writes kind api -∗
    receiver p obj -∗ receiver k key -∗ receiver q value -∗ runtime w None -∗
    WP call_three client p (val_of_loc k) q {{ v, receiver p obj ∗ receiver k key ∗ receiver q value ∗
      status_post runtime (write_call writes kind obj key (Some value) w) v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hk Hq Hw".
    iPoseProof ("Hapi" $! p k q obj key value w with "[] Hp Hk Hq Hw") as "Hcall"; first done.
    destruct kind; iApply (wp_forward_three client api PtrOp with "Hfn Hcall");
      (apply val_of_loc_n_length || apply mem_cast_id_loc).
  Qed.

  Lemma wp_delete_client kind client api p k obj key w :
    write_allowed writes kind w obj key ->
    fntbl_entry client (delete_client kind api) -∗ delete_spec runtime receiver writes kind api -∗
    receiver p obj -∗ receiver k key -∗ runtime w None -∗
    WP call_pair client p k {{ v, receiver p obj ∗ receiver k key ∗
      status_post runtime (write_call writes kind obj key None w) v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hk Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hk Hw"); done.
  Qed.

  Variable arrays : array_model World Object Exception.
  Variable sort_effect : Object -> World -> api_result unit Exception -> World -> Prop.

  Lemma wp_append_client client api p q obj value items w :
    contents arrays ListPayload w obj = Some items ->
    fntbl_entry client (impl_client_list_append api) -∗ append_spec runtime receiver arrays api -∗
    receiver p obj -∗ receiver q value -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p obj ∗ receiver q value ∗ ∃ out after,
      ⌜match out with
       | Returned _ => contents arrays ListPayload after obj = Some (items ++ [value])%list
       | Raised e => index_failure arrays ResizeFailed w e after end⌝ ∗
      int_result runtime status_code out after v }}.
  Proof.
    iIntros (Hitems) "Hfn #Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iPoseProof ("Hapi" $! p q obj value items w with "[] Hp Hq Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after Happend) "Hresult".
    iExists out, after. iFrame. iPureIntro.
    destruct out as [[]|e]; [eapply append_contents; eauto | inversion Happend; auto].
  Qed.

  Lemma wp_order_client op client api p obj items w :
    contents arrays ListPayload w obj = Some items ->
    fntbl_entry client (match op with ReverseList => impl_client_list_reverse api
                                    | SortList => impl_client_list_sort api end) -∗
    order_spec runtime receiver arrays sort_effect op api -∗ receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p obj ∗
      status_post runtime (order_call arrays sort_effect op obj items w) v }}.
  Proof.
    iIntros (Hitems) "Hfn #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn");
      iApply ("Hapi" $! p obj items w with "[] Hp Hw"); done.
  Qed.

  Variable tables : table_model World Object Exception.

  Definition key_client action :=
    match action with
    | ContainsKey Dictionary => impl_client_dict_contains
    | ContainsKey SetTable => impl_client_set_contains
    | DiscardKey => impl_client_set_discard
    end.

  Lemma wp_key_client action client api p q obj key w :
    table_allowed tables action w obj ->
    fntbl_entry client (key_client action api) -∗ key_spec runtime receiver tables action api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ key_post runtime receiver tables action p q obj key w }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hq Hw".
    destruct action as [[]|]; iApply (wp_forward_pair with "Hfn");
      iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_add_client client api p q obj key w :
    mutable_set tables w obj ->
    fntbl_entry client (impl_client_set_add api) -∗ set_add_spec runtime receiver tables api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p obj ∗ receiver q key ∗
      status_post runtime (add_key tables obj key w) v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_clear_client client api p obj w :
    mutable_set tables w obj ->
    fntbl_entry client (impl_client_set_clear api) -∗ set_clear_spec runtime receiver tables api -∗
    receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p obj ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
      ∃ after, ⌜empty_set tables obj w after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_pop_client client api p obj w :
    mutable_set tables w obj ->
    fntbl_entry client (impl_client_set_pop api) -∗
    set_pop_spec runtime receiver owned_ref tables api -∗ receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p obj ∗ ∃ out after,
      ⌜pop_key tables obj w out after⌝ ∗ new_ref_result runtime owned_ref out after v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.
End Clients.
