From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Dictionary Mutation DictTake.
From SnakeEyes.Iris Require Import Contract DictTake.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference Stack Dictionary
  Binding Branch Keyed Status Mutation.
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
    iIntros (Hd) "Hfn Hget Hretain Hp Hq Hw".
    iPoseProof (wp_promote_call model runtime receiver owned_ref live address
      get retain p q obj key w Hd with "Hget Hretain Hp Hq Hw") as "H".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "H"). iIntros (ptr) "H".
    iApply (wp_wand with "H"). iIntros (v) "Hv".
    iApply wps_return. by iFrame.
  Qed.

  Variable writes : write_model World Object Exception.
  Variable release : Object -> option Exception -> World -> World -> Prop.

  Lemma wp_take client get remove drop p q x key w :
    dictionary model w x -> deletable model writes x key w ->
    fntbl_entry client (impl_client_dict_take remove get drop) -∗
    dict_ref_spec model runtime receiver owned_ref get -∗
    delete_spec runtime receiver writes DictWrite remove -∗
    decref_spec runtime owned_ref release drop -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q
      {{ take_post model writes release runtime receiver owned_ref pointer_value p q x key w }}.
  Proof.
    iIntros (Hvalid Hdelete) "Hfn Hget Hremove Hdrop Hp Hq Hw".
    iEval (rewrite dict_ref_spec_equiv) in "Hget".
    iEval (rewrite delete_spec_equiv) in "Hremove".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_take model writes release runtime receiver owned_ref pointer_value
      (val_of_loc NULL_loc) (optional_entry owned_ref get)
      (int_binding status_code (key_expr remove))
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p q x key w (val_to_of_loc _) Hvalid Hdelete
      with "Hget Hremove Hdrop Hp Hq Hw") as "H".
    iApply (wp_call (val_of_loc client) [val_of_loc p;val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (slot rest ->) "[Hslot Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? lastarg ? Hb Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ slot ↦|void*| ∗
        take_post model writes release runtime receiver owned_ref pointer_value p q x key w v)%I).
      iSplitL "Ha Hb Hslot H"; last first.
      { iIntros (v) "(Ha & Hb & Hslot & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply @wp_value. simpl.
      iApply (wp_wand with "(H Hslot)"). iIntros (status) "H".
      iDestruct "H" as (out ptr Hstatus) "(Hslot & Href & H)".
      iEval (rewrite optional_ref_equiv) in "Href".
      iSpecialize ("H" $! (val_of_loc ptr) with "Href").
      iApply (wp_int_eq _ _ _ (optional_status out) 1); [done|apply (i2v_bool_Some true)|].
      iNext. iApply wps_if; first apply i2v_bool_Some.
      destruct out as [[value|]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wp_wand with "H"). iIntros (code) "H".
        iDestruct "H" as (result Hz) "H".
        iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct result as [[]|e]; simpl.
        * do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
          wps_bind. iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
          iDestruct (forget_pointer _ _ Hslot with "Hslot") as "Hslot".
          iApply wps_return. by iFrame.
        * iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
          iNext. simpl. wps_bind.
          iApply (wp_call_pointer _ _ _ _ Hslot with "Hslot"). iIntros "Hslot".
          iDestruct (forget_pointer _ _ Hslot with "Hslot") as "Hslot".
          iApply (wp_wand with "H"). iIntros (u) "H".
          iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
          iApply wps_return. by iFrame.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iDestruct (forget_pointer _ _ Hslot with "Hslot") as "Hslot". by iFrame.
      + do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        iApply wps_return.
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iDestruct (forget_pointer _ _ Hslot with "Hslot") as "Hslot". by iFrame.
  Qed.
End Clients.
