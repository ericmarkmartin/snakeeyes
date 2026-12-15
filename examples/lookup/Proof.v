From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dictionary Lookup.
From SnakeEyes.CAPI Require Import Binary Stack StackPair Status Dictionary Lookup.
From SnakeEyes.Examples.Lookup Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : lookup_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable unicode : World -> Object -> Prop.

  Lemma wp_get_client kind client api p q obj key w :
    valid_key unicode kind w key ->
    fntbl_entry client (match kind with Attribute => impl_client_attr api
                                      | Item => impl_client_item api end) -∗
    get_spec model runtime receiver owned_ref unicode kind api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ get_post model runtime receiver owned_ref kind p q obj key w }}.
  Proof.
    iIntros (Hkey) "Hfn #Hapi Hp Hq Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Definition presence_client kind policy :=
    match kind, policy with
    | Attribute, Propagate => impl_client_has_attr_checked
    | Attribute, ReportUnraisable => impl_client_has_attr
    | Item, Propagate => impl_client_has_item_checked
    | Item, ReportUnraisable => impl_client_has_item
    end.

  Lemma wp_presence_client kind policy client api p q obj key w :
    valid_key unicode kind w key ->
    fntbl_entry client (presence_client kind policy api) -∗
    presence_spec model runtime receiver unicode kind policy api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ presence_post model runtime receiver kind policy p q obj key w }}.
  Proof.
    iIntros (Hkey) "Hfn #Hapi Hp Hq Hw".
    destruct kind, policy; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_optional_client kind client api p q obj key w :
    valid_key unicode kind w key ->
    fntbl_entry client (match kind with Attribute => impl_client_optional_attr api
                                      | Item => impl_client_optional_item api end) -∗
    optional_spec model runtime receiver owned_ref unicode kind api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, ∃ out after,
      optional_post model runtime receiver owned_ref kind p q obj key w out after v }}.
  Proof.
    iIntros (Hkey) "Hfn #Hapi Hp Hq Hw".
    have Hbody : (match kind with Attribute => impl_client_optional_attr api
                                | Item => impl_client_optional_item api end) =
                 impl_client_optional_attr api by destruct kind; done.
    rewrite Hbody.
    iApply (wp_pair_local (void*) "receiver" "value" "result" with "Hfn"); [done|done|done|].
    iIntros (a b slot Ha Hb) "Ha Hb Hslot".
    iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
    iApply wps_goto. { rewrite /pair_local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply @wp_value. simpl.
    iPoseProof ("Hapi" with "[] Hp Hq Hw Hslot") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (status) "Hpost".
    iDestruct "Hpost" as (out after ptr Hstatus) "[Hslot Hresult]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
    iDestruct (forget_pointer _ _ Hslot with "Hslot") as "Hslot".
    iApply wps_return. iFrame "Ha Hb Hslot". by iExists out, after.
  Qed.

  Lemma wp_checked_client kind client api p q obj key w :
    valid_key unicode kind w key ->
    fntbl_entry client (presence_client kind Propagate api) -∗
    presence_spec model runtime receiver unicode kind Propagate api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜presence model kind obj key w Propagate out after ∧
       (val_to_Z v i32 = Some 0 -> optional_lookup model kind obj key w (Returned None) after)⌝ ∗
      int_result runtime bool_code out after v }}.
  Proof.
    iIntros (Hkey) "Hfn Hapi Hp Hq Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn");
      by iApply (wp_checked_presence with "Hapi Hp Hq Hw").
  Qed.

  Lemma wp_optional_exact_dict (tables : dict_model World Object Exception) client api p q x k w :
    dictionary_route model tables w x ->
    fntbl_entry client (impl_client_optional_item api) -∗
    optional_spec model runtime receiver owned_ref unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗ ∃ out after,
      dict_owned_post tables runtime owned_ref x k w out after v }}.
  Proof.
    iIntros (Hroute) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_optional_client Item client api p q x k w I
      with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after) "($ & $ & %Hstep & H)".
    iExists out, after. rewrite /dict_owned_post -(exact_item model tables w x k Hroute).
    by iFrame.
  Qed.
End Clients.
