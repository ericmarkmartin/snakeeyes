From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Attributes.
From SnakeEyes.Iris Require Import Attributes.
From SnakeEyes.CAPI Require Import Binary Ternary Branch Status Reference Binding Attributes.
From SnakeEyes.Examples.Attributes Require Import Code.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Context {W E Slot : Type}.
  Variable model : attribute_model W Id Slot E.
  Variable dictionaries : dictionary_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> Id -> iProp Σ.

  Lemma wp_get client api p q x name w :
    fntbl_entry client (impl_client_generic_get api) -∗
    generic_get_spec model runtime receiver owned_ref api -∗
    receiver p x -∗ receiver q name -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q name ∗
      object_post runtime owned_ref (generic_get model x name w) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply (wp_generic_get with "Hapi Hp Hq Hw").
  Qed.

  Lemma wp_set client api p k q x name value w :
    ~ is_class (graph model w) x ->
    fntbl_entry client (impl_client_generic_set api) -∗
    generic_set_spec model runtime receiver api -∗
    receiver p x -∗ receiver k name -∗ live_argument receiver q value -∗ runtime w None -∗
    WP call_three client p (val_of_loc k) q {{ v, receiver p x ∗ receiver k name ∗
      live_argument receiver q value ∗ status_post runtime (generic_set model x name value w) v }}.
  Proof.
    iIntros (Hx) "Hfn Hapi Hp Hk Hq Hw".
    iApply (wp_forward_three client api PtrOp with "Hfn");
      [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iApply (wp_generic_set with "Hapi Hp Hk Hq Hw"). done.
  Qed.

  Lemma wp_dict client api p x w :
    fntbl_entry client (impl_client_get_dict api) -∗
    get_dict_spec runtime receiver owned_ref dictionaries api -∗
    receiver p x -∗ runtime w None -∗
    WP call_pair client p NULL_loc {{ v, receiver p x ∗
      object_post runtime owned_ref (generic_get_dict dictionaries x w) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw". iApply (wp_forward_pair with "Hfn").
    iApply (wp_get_dict with "Hapi Hp Hw").
  Qed.

  Lemma wp_replace_dict client api p q x value w :
    replace_allowed dictionaries w x ->
    fntbl_entry client (impl_client_set_dict api) -∗
    set_dict_spec runtime receiver dictionaries api -∗
    receiver p x -∗ live_argument receiver q value -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) NULL_loc {{ v, receiver p x ∗ live_argument receiver q value ∗
      status_post runtime (generic_set_dict dictionaries x value w) v }}.
  Proof.
    iIntros (Hx) "Hfn Hapi Hp Hq Hw".
    iApply (wp_forward_three client api PtrOp with "Hfn");
      [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iApply (wp_set_dict with "Hapi Hp Hq Hw"). done.
  Qed.

  (* A known getter can be a Python method. The class and the instance
     need not retain their original contents after it returns. *)
  Lemma wp_data_descriptor client api p q x name w key d g f :
    plain_name model w x name = Some key ->
    class_field (graph model w) (ancestors model w) x key = Some d ->
    getter (descriptor model w d) = Some g -> setter (descriptor model w d) = Some f ->
    fntbl_entry client (impl_client_generic_get api) -∗
    generic_get_spec model runtime receiver owned_ref api -∗
    receiver p x -∗ receiver q name -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q name ∗
      object_post runtime owned_ref (invoke_get model g d x w) v }}.
  Proof.
    iIntros (Hname Hd Hg Hf) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_get with "Hfn Hapi Hp Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    by iEval (rewrite /generic_get Hname /read_route_at /read_field Hd
      (data_getter_first _ _ _ _ _ Hg Hf)) in "Hpost".
  Qed.

  Inductive read_back x name value w : api_result Id E -> W -> Prop :=
  | SetError e after : generic_set model x name value w (Raised e) after ->
      read_back x name value w (Raised e) after
  | SetThenRead mid out after : generic_set model x name value w (Returned tt) mid ->
      generic_get model x name mid out after -> read_back x name value w out after.

  Definition read_back_post p k q x name value w v :=
    (receiver p x ∗ receiver k name ∗ live_argument receiver q value ∗
      object_post runtime owned_ref (read_back x name value w) v)%I.

  Lemma wp_set_get client get set p k q x name value w :
    ~ is_class (graph model w) x ->
    fntbl_entry client (impl_client_set_get get set) -∗
    generic_get_spec model runtime receiver owned_ref get -∗
    generic_set_spec model runtime receiver set -∗
    receiver p x -∗ receiver k name -∗ live_argument receiver q value -∗ runtime w None -∗
    WP call_three client p (val_of_loc k) q {{ read_back_post p k q x name value w }}.
  Proof.
    iIntros (Hx) "Hfn #Hget #Hset Hp Hk Hq Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc k; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - repeat constructor; apply val_of_loc_n_length.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? lastarg ? Hc Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗
        read_back_post p k q x name value w v)%I).
      iSplitL "Ha Hb Hc Hp Hk Hq Hw"; last first.
      { iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
      iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hb"); [by right | apply val_to_of_loc | exact Hb | apply val_of_loc_n_length |].
      iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc.
      iApply (wp_deref with "Hc"); [by right | apply val_to_of_loc | exact Hc | apply val_of_loc_n_length |].
      iNext. iIntros (st'') "Hc". rewrite mem_cast_id_loc.
      iPoseProof (wp_generic_set _ _ _ _ _ _ _ _ _ _ _ Hx with "Hset Hp Hk Hq Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (status) "(Hp & Hk & Hq & Hpost)".
      iDestruct "Hpost" as (out mid Hset) "Hresult".
      iEval (rewrite int_result_equiv) in "Hresult".
      iDestruct "Hresult" as "[%Hstatus Hw]".
      iApply (wp_int_eq _ _ _ _ 0); [exact Hstatus | apply (i2v_bool_Some false) |].
      iNext. iApply wps_if; first apply i2v_bool_Some.
      iAssert (c ↦|void*|)%I with "[Hc]" as "Hc".
      { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
      destruct out as [[]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Ha"); [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
        iNext. iIntros (st1) "Ha". rewrite mem_cast_id_loc.
        iApply (wp_deref with "Hb"); [by right | apply val_to_of_loc | exact Hb | apply val_of_loc_n_length |].
        iNext. iIntros (st2) "Hb". rewrite mem_cast_id_loc.
        iPoseProof (wp_generic_get with "Hget Hp Hk Hw") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hk & Hpost)".
        iDestruct "Hpost" as (out after Hread) "Hresult". iApply wps_return.
        iFrame "Hc". iSplitL "Ha".
        { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
        iSplitL "Hb".
        { iExists (val_of_loc k). iFrame. eauto using val_of_loc_n_length. }
        iFrame "Hp Hk Hq". iExists out, after. iFrame.
        iPureIntro. eapply SetThenRead; eassumption.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Hc". iSplitL "Ha".
        { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
        iSplitL "Hb".
        { iExists (val_of_loc k). iFrame. eauto using val_of_loc_n_length. }
        iFrame "Hp Hk Hq". iExists (Raised e), mid. iSplit.
        { iPureIntro. by apply SetError. }
        iFrame. eauto using val_to_of_loc.
  Qed.

  (* Fresh storage avoids dropping an old value. A plain lookup after
     the store still needs evidence about the class at that point. *)
  Corollary wp_set_get_fresh client get set p k q x name y w key :
    ~ is_class (graph model w) x ->
    plain_name model w x name = Some key ->
    write_route_at model w x key = StoreField ->
    field_at (graph model w) x key = None ->
    (forall mid, generic_set model x name (Some y) w (Returned tt) mid ->
       plain_name model mid x name = Some key /\
       class_field (graph model mid) (ancestors model mid) x key = None) ->
    fntbl_entry client (impl_client_set_get get set) -∗
    generic_get_spec model runtime receiver owned_ref get -∗
    generic_set_spec model runtime receiver set -∗
    receiver p x -∗ receiver k name -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_three client p (val_of_loc k) q {{ v, receiver p x ∗ receiver k name ∗
      live_argument receiver q (Some y) ∗ ∃ out after,
      ⌜match out with
        | Returned obj => obj = y /\ generic_set model x name (Some y) w (Returned tt) after
        | Raised e => generic_set model x name (Some y) w (Raised e) after
        end⌝ ∗ new_ref_result runtime owned_ref out after v }}.
  Proof.
    iIntros (Hx Hname Hwrite Hempty Hclass) "Hfn Hget Hset Hp Hk Hq Hw".
    iPoseProof (wp_set_get _ _ _ _ _ _ _ _ _ _ Hx with "Hfn Hget Hset Hp Hk Hq Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & $ & Hpost)".
    iDestruct "Hpost" as (out after Hread) "Hresult". iExists out, after. iFrame.
    iPureIntro. destruct Hread as [e after Herror | mid out after Hset Hget]; first done.
    destruct (Hclass mid Hset) as [Hkey Hnone].
    destruct (write_read_new model x name key y w mid out after
      Hname Hwrite Hempty Hset Hkey Hnone Hget) as [-> ->]. by split.
  Qed.
End Clients.
