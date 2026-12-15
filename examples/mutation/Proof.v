From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Mutation.
From SnakeEyes.Iris Require Import Contract CollectionCall WriteThenDelete KeyedThen.
Require SnakeEyes.Iris.Mutation.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Status Reference Binding Stack
  Keyed CollectionCall Mutation.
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
    iIntros (Hitems) "Hfn Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    by iApply (wp_append_call with "Hapi Hp Hq Hw").
  Qed.

  Definition append_reverse_post p q x y items w v :=
    (receiver p x ∗ receiver q y ∗
      status_post runtime (Iris.Mutation.append_reverse_result arrays x y items w) v)%I.

  Lemma wp_append_reverse_client client append reverse p q x y items w :
    contents arrays ListPayload w x = Some items ->
    fntbl_entry client (impl_client_append_reverse append reverse) -∗
    append_spec runtime receiver arrays append -∗
    order_spec runtime receiver arrays sort_effect ReverseList reverse -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair client p q {{ append_reverse_post p q x y items w }}.
  Proof.
    iIntros (Hitems) "Hfn Happend Hreverse Hp Hq Hw".
    iEval (rewrite append_spec_equiv) in "Happend".
    iEval (rewrite order_spec_equiv) in "Hreverse".
    iPoseProof (Iris.Mutation.run_append_reverse runtime receiver arrays sort_effect
      (int_binding status_code (key_expr append)) (int_binding status_code (call_ptr reverse))
      p q x y items w Hitems with "Happend Hreverse Hp Hq Hw") as "H".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? t ? Ha Ht]; subst.
      inversion Ht as [|b ? u ? Hb Hu]; subst. inversion Hu; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ append_reverse_post p q x y items w v)%I).
      iSplitL "Ha Hb H"; last first.
      { iIntros (v) "(Ha & Hb & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hz) "H".
      iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [[]|e]; simpl.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iApply (wp_wand with "H"). iIntros (r) "H".
        iDestruct "H" as (result Hstatus) "(Hp & Hq & H)".
        iDestruct "H" as (after Hout) "Hw". iApply wps_return.
        iFrame "Ha Hb". rewrite /append_reverse_post. iFrame "Hp Hq".
        iExists result, after. rewrite int_result_equiv. by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return. iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct "H" as "(Hp & Hq & H)". iDestruct "H" as (after Hout) "Hw".
        iFrame "Ha Hb". rewrite /append_reverse_post. iFrame "Hp Hq".
        iExists (Raised e), after. by iFrame.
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

  Lemma wp_clear_pop_client client clear pop p x w :
    mutable_set tables w x ->
    (∀ mid, empty_set tables x w mid -> mutable_set tables mid x) ->
    fntbl_entry client (impl_client_set_clear_pop clear pop) -∗
    set_clear_spec runtime receiver tables clear -∗
    set_pop_spec runtime receiver owned_ref tables pop -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ result, receiver p x ∗
      object_post runtime owned_ref (cleared (pop_key tables) (empty_set tables) x w) result }}.
  Proof.
    iIntros (Hset Hstable) "Hfn Hclear Hpop Hp Hw".
    iPoseProof (wp_clear_pop runtime receiver owned_ref tables clear pop p x w Hset Hstable
      with "Hclear Hpop Hp Hw") as "H".
    iApply (wp_clear_then with "Hfn"). iApply (wp_wand with "H"). by iIntros (v) "[_ $]".
  Qed.

  Definition put_remove_post p k q x key value w v :=
    (receiver p x ∗ receiver k key ∗ receiver q value ∗
      status_post runtime (write_then_delete writes DictWrite x key value w) v)%I.

  Lemma wp_put_remove client put remove p k q x key value w :
    is_dictionary writes w x ->
    (∀ mid, write_call writes DictWrite x key (Some value) w (Returned tt) mid ->
      is_dictionary writes mid x) ->
    fntbl_entry client (impl_client_dict_put_remove remove put) -∗
    set_spec runtime receiver writes DictWrite put -∗
    delete_spec runtime receiver writes DictWrite remove -∗
    receiver p x -∗ receiver k key -∗ receiver q value -∗ runtime w None -∗
    WP call_three client p (val_of_loc k) q {{ put_remove_post p k q x key value w }}.
  Proof.
    iIntros (Hvalid Hstable) "Hfn Hput Hremove Hp Hk Hq Hw".
    iEval (rewrite set_spec_equiv) in "Hput".
    iEval (rewrite delete_spec_equiv) in "Hremove".
    iPoseProof (run_write_then_delete runtime receiver writes DictWrite
      (int_binding status_code (assign_expr put)) (int_binding status_code (key_expr remove))
      p k q x key value w Hvalid Hstable with "Hput Hremove Hp Hk Hq Hw") as "H".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc k; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? first ? Ha Hfirst]; subst.
      inversion Hfirst as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? lastarg ? Hc Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗
        put_remove_post p k q x key value w v)%I).
      iSplitL "Ha Hb Hc H"; last first.
      { iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
      iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hz) "H".
      iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [[]|e]; simpl.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wp_wand with "H"). iIntros (r) "H".
        iDestruct "H" as (result Hstatus) "(Hp & Hk & Hq & H)".
        iDestruct "H" as (after Hout) "Hw". iApply wps_return.
        iFrame "Ha Hb Hc". rewrite /put_remove_post. iFrame "Hp Hk Hq".
        iExists result, after. rewrite int_result_equiv. by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iDestruct "H" as "(Hp & Hk & Hq & H)". iDestruct "H" as (after Hout) "Hw".
        iFrame "Ha Hb Hc". rewrite /put_remove_post. iFrame "Hp Hk Hq".
        iExists (Raised e),after. by iFrame.
  Qed.

  Definition add_contains := keyed_then (add_key tables) (key_call tables (ContainsKey SetTable)).
  Definition add_contains_post p q x key w v :=
    (receiver p x ∗ receiver q key ∗
      integer_post runtime bool_code (add_contains x key w) v)%I.

  Lemma wp_add_contains client put test p q x key w :
    mutable_set tables w x ->
    (∀ mid, add_key tables x key w (Returned tt) mid -> table_family tables SetTable mid x) ->
    fntbl_entry client (impl_client_set_add_contains put test) -∗
    set_add_spec runtime receiver tables put -∗ key_spec runtime receiver tables (ContainsKey SetTable) test -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ add_contains_post p q x key w }}.
  Proof.
    iIntros (Hvalid Hnext) "Hfn Hput Htest Hp Hq Hw".
    iEval (rewrite set_add_spec_equiv) in "Hput".
    iEval (rewrite key_spec_equiv) in "Htest".
    iPoseProof (run_keyed_then runtime receiver receiver
      (λ w x _, mutable_set tables w x) (λ w x _, table_family tables SetTable w x)
      (add_key tables) (key_call tables (ContainsKey SetTable))
      (int_binding status_code (key_expr put)) (int_binding bool_code (key_expr test))
      p q x key w Hvalid ltac:(intros [] mid; apply Hnext)
      with "Hput Htest Hp Hq Hw") as "H".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? first ? Ha Hfirst]; subst.
      inversion Hfirst as [|b ? rest ? Hb Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ add_contains_post p q x key w v)%I).
      iSplitL "Ha Hb H"; last first.
      { iIntros (v) "(Ha & Hb & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hz) "H".
      iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct out as [[]|e]; simpl.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wp_wand with "H"). iIntros (r) "H".
        iDestruct "H" as (result Hstatus) "(Hp & Hq & H)".
        iDestruct "H" as (after Hout) "Hw". iApply wps_return.
        iFrame "Ha Hb". rewrite /add_contains_post. iFrame "Hp Hq".
        iExists result, after. rewrite int_result_equiv. by iFrame.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iDestruct "H" as "(Hp & Hq & H)". iDestruct "H" as (after Hout) "Hw".
        iFrame "Ha Hb". rewrite /add_contains_post. iFrame "Hp Hq".
        iExists (Raised e),after. by iFrame.
  Qed.
End Clients.
