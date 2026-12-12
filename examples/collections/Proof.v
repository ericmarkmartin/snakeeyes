From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Collections.
From SnakeEyes.CAPI Require Import Unary Nullary Reference Collections.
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
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iPoseProof ("Hapi" $! p obj w pairs with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. iFrame "Hpost". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.
End Clients.
