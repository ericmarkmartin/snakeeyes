From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Collections.
From SnakeEyes.Iris Require Import CollectionCall.
From SnakeEyes.CAPI Require Import Unary Nullary Reference Stack CollectionCall Collections.
From SnakeEyes.Examples.Collections Require Import Code.

Definition collect_client op :=
  match op with
  | Project Dict Keys => impl_client_dict_keys
  | Project Dict Values => impl_client_dict_values
  | Project Dict Items => impl_client_dict_items
  | Project Mapping Keys => impl_client_mapping_keys
  | Project Mapping Values => impl_client_mapping_values
  | Project Mapping Items => impl_client_mapping_items
  | DictCopy => impl_client_dict_copy
  | ListTuple => impl_client_list_tuple
  | SequenceList => impl_client_sequence_list
  | SequenceTuple => impl_client_sequence_tuple
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : collection_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Lemma wp_collect_client op client api p obj w :
    allowed model op w obj ->
    fntbl_entry client (collect_client op api) -∗
    collect_spec model runtime receiver owned_ref op api -∗
    receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p obj ∗
      object_post runtime owned_ref (collect_call model op obj w) v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hw".
    have Hbody : collect_client op api = impl_client_dict_keys api.
    { destruct op as [src what| | | |]; try done. destruct src, what; done. }
    rewrite Hbody. iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_set_new_client (frozen : bool) client api p input w :
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) api) -∗
    set_new_spec model runtime receiver owned_ref frozen api -∗
    live_argument receiver p input -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p input ∗
      object_post runtime owned_ref (set_call model frozen input w) v }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct frozen; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_dict_new_client client api w :
    fntbl_entry client (impl_client_dict_new api) -∗
    dict_new_spec model runtime owned_ref api -∗ runtime w None -∗
    WP Call (Val client) [] {{ object_post runtime owned_ref (dict_new_call model w) }}.
  Proof.
    iIntros "Hfn #Hapi Hw". iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_dict_clear_client client api p obj w pairs :
    entries model w obj = Some pairs ->
    fntbl_entry client (impl_client_dict_clear api) -∗
    dict_clear_spec model runtime receiver api -∗ receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ _, receiver p obj ∗ ∃ after,
      ⌜clear_dict model obj w after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hentries) "Hfn #Hapi Hp Hw".
    iApply (wp_unary with "Hfn"). iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hframe with "Harg"). iIntros "Harg".
    iDestruct (forget_pointer _ _ Hframe with "Harg") as "Harg".
    iPoseProof ("Hapi" $! p obj w pairs with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. by iFrame.
  Qed.

  Lemma wp_exact_tuple_client client api p x w :
    exact_array model TuplePayload w x = true ->
    fntbl_entry client (impl_client_sequence_tuple api) -∗
    collect_spec model runtime receiver owned_ref SequenceTuple api -∗ receiver p x -∗
    runtime w None -∗ WP call_ptr client p {{ v,
      receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_reuse_tuple with "Hapi Hp Hw").
  Qed.

  Lemma wp_exact_mapping_client what client api p x w :
    exact_dict model w x = true ->
    fntbl_entry client (collect_client (Project Mapping what) api) -∗
    collect_spec model runtime receiver owned_ref (Project Mapping what) api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      object_post runtime owned_ref (collect_call model (Project Dict what) x w) v }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hp Hw".
    iPoseProof (wp_mapping_exact model runtime receiver owned_ref what api p x w Hexact
      with "Hapi Hp Hw") as "H". destruct what; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Lemma wp_clear_keys_client client clear keys p x w pairs :
    entries model w x = Some pairs ->
    fntbl_entry client (impl_client_clear_keys clear keys) -∗
    dict_clear_spec model runtime receiver clear -∗
    collect_spec model runtime receiver owned_ref (Project Mapping Keys) keys -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned_ref
      (cleared (collect_call model (Project Mapping Keys)) (clear_dict model) x w) v }}.
  Proof.
    iIntros (Hentries) "Hfn Hclear Hkeys Hp Hw". iApply (wp_clear_then with "Hfn").
    by iApply (wp_clear_lookup model runtime receiver owned_ref Keys clear keys p x w pairs
      Hentries with "Hclear Hkeys Hp Hw").
  Qed.
End Clients.
