From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dictionary.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference Dictionary.
From SnakeEyes.Examples.Dictionary Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : dict_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable live : World -> Object -> Prop.
  Variable address : World -> Object -> loc.

  Lemma wp_dict_get_client policy client api p q obj key w :
    dictionary model w obj ->
    fntbl_entry client (match policy with
      | Checked => impl_client_dict_checked api | Suppress => impl_client_dict_get api end) -∗
    dict_get_spec model runtime receiver live address policy api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ dict_get_post model runtime receiver live address policy p q obj key w }}.
  Proof.
    iIntros (Hd) "Hfn #Hapi Hp Hq Hw".
    destruct policy; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_dict_ref_client client api p q slot obj key w :
    dictionary model w obj ->
    fntbl_entry client (impl_client_dict_ref api) -∗ dict_ref_spec model runtime receiver owned_ref api -∗
    receiver p obj -∗ receiver q key -∗ slot ↦|void*| -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) slot
      {{ dict_ref_post model runtime receiver owned_ref p q slot obj key w }}.
  Proof.
    iIntros (Hd) "Hfn #Hapi Hp Hq Hslot Hw".
    iApply (wp_forward_three client api PtrOp with "Hfn");
      [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iApply ("Hapi" with "[] Hp Hq Hslot Hw"). done.
  Qed.

  Lemma wp_new_ref_client client api p obj w err :
    fntbl_entry client (impl_client_new_ref api) -∗ newref_spec runtime receiver owned_ref api -∗
    live_argument receiver p (Some obj) -∗ runtime w err -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some p⌝ ∗ live_argument receiver p (Some obj) ∗
      optional_ref owned_ref (Some obj) v ∗ runtime w err }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  (* The same owned result as GetItemRef, without exposing an output slot
     or status code. No intervening operation can invalidate the borrow. *)
  Lemma wp_dict_promote_client client get retain p q obj key w :
    dictionary model w obj ->
    fntbl_entry client (impl_client_dict_promote get retain) -∗
    dict_get_spec model runtime receiver live address Checked get -∗
    xnewref_spec runtime owned_ref live address retain -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p obj ∗ receiver q key ∗ ∃ out after,
      dict_owned_post model runtime owned_ref obj key w out after v }}.
  Proof.
    iIntros (Hd) "Hfn #Hget #Hretain Hp Hq Hw". iApply (wp_pair with "Hfn").
    iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha");
      [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hb");
      [by right | apply val_to_of_loc | exact Hb | apply val_of_loc_n_length |].
    iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc.
    iPoseProof ("Hget" with "[] Hp Hq Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (ptr) "(Hp & Hq & Hpost)".
    iDestruct "Hpost" as (out after Hget) "Hborrow".
    apply (checked_lookup _ _ _ _ _ _ _ eq_refl) in Hget.
    destruct (encode_result id None out) as [item err] eqn:Hencoded.
    iDestruct "Hborrow" as "[%Hlive Hw]".
    iPoseProof ("Hretain" $! ptr item after err with "[] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "(_ & Href & Hw)".
    iApply wps_return. iSplitL "Ha".
    - iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
    - iSplitL "Hb".
      { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
      iFrame "Hp Hq". iExists out, after. rewrite /dict_owned_post Hencoded. by iFrame.
  Qed.
End Clients.
