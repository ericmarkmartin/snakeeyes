From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol Iteration.
From SnakeEyes.CAPI Require Import Unary Exception Reference Iteration Discard.
From SnakeEyes.Examples.Iteration Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable capabilities : World -> Object -> capability -> bool.
  Variable lookup : iteration_kind -> World -> Object -> option Slot.
  Variable invoke : iteration_kind -> iter_route Slot -> Object -> World ->
    api_result Object Exception -> World -> Prop.

  Lemma wp_get_iter_client kind client api p o w :
    fntbl_entry client (match kind with Synchronous => impl_client_get_iter api
                                      | Asynchronous => impl_client_get_aiter api end) -∗
    get_iter_spec runtime receiver owned_ref capabilities lookup invoke kind api -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ get_iter_post runtime receiver owned_ref capabilities lookup invoke kind p o w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct kind; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_self_iter_client client api p o w :
    fntbl_entry client (impl_client_self_iter api) -∗
    self_iter_spec runtime receiver owned_ref api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some p /\ p.2 <> 0⌝ ∗
      receiver p o ∗ owned_ref p o ∗ runtime w None }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_retain client inc p obj w err :
    fntbl_entry client (impl_client_retain inc) -∗ incref_spec runtime receiver owned_ref inc -∗
    live_argument receiver p obj -∗ runtime w err -∗
    WP call_ptr client p {{ v, ⌜v = val_of_loc p⌝ ∗ live_argument receiver p obj ∗
      optional_ref owned_ref obj v ∗ runtime w err }}.
  Proof.
    iIntros "Hfn #Hinc Hp Hw". iApply (wp_unary with "Hfn").
    iIntros (frame blocks Hframe) "Harg". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "(Hinc Hp Hw)"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_deref with "Harg");
      [by right | apply val_to_of_loc | exact Hframe | apply val_of_loc_n_length |].
    iNext. iIntros (st') "Harg". rewrite mem_cast_id_loc.
    iApply wps_return. iSplitL "Harg".
    - iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
    - by iFrame.
  Qed.

  Variable advance : Object -> World -> api_result (option Object) Exception -> World -> Prop.
  Variable is_stop : Exception -> bool.
  Variable release_stop : Exception -> World -> World -> Prop.
  Variable release : Object -> option Exception -> World -> World -> Prop.
  Variable exception_type : World -> Exception -> loc.

  Lemma wp_next_client client api p o w :
    supports CheckIterator (capabilities w o) = true ->
    fntbl_entry client (impl_client_next api) -∗
    next_spec runtime receiver owned_ref capabilities advance is_stop release_stop api -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ next_post runtime receiver owned_ref advance is_stop release_stop p o w }}.
  Proof.
    iIntros (Hiter) "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  (* The item token is consumed exactly where the C client calls Py_DecRef.
     Only a yielded item can have additional cleanup effects at that point. *)
  Lemma wp_skip_error client occurred next dec p o w :
    supports CheckIterator (capabilities w o) = true ->
    fntbl_entry client (impl_client_skip_error occurred next dec) -∗
    next_spec runtime receiver owned_ref capabilities advance is_stop release_stop next -∗
    decref_spec runtime owned_ref release dec -∗ occurred_spec runtime exception_type occurred -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p o ∗ ∃ item err mid after,
      ⌜next_call advance is_stop release_stop o w item err mid⌝ ∗
      ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros (Hiter) "Hfn #Hnext #Hdec #Hoccurred Hp Hw".
    iApply (wp_discard runtime receiver owned_ref release exception_type
      (next_call advance is_stop release_stop o w) client occurred next dec p o
      with "Hfn Hdec Hoccurred").
    iApply ("Hnext" with "[] Hp Hw"). done.
  Qed.
End Clients.
