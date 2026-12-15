From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Modules.
From SnakeEyes.Iris Require Import Contract Modules.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Forward Branch Status Reference CString Binding Modules.
From SnakeEyes.Examples.Modules Require Import Code.
Local Open Scope string_scope.

Definition field (file : bool) := if file then ModuleFile else ModuleName.
Definition add_client mode :=
  match mode with
  | Keep => impl_client_add_ref
  | TakeOnSuccess => impl_client_add_object
  | TakeAlways => impl_client_add
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : module_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_new client api :
    fntbl_entry client (impl_client_new_module api) -∗
    new_module_spec model runtime owned_ref api -∗ new_module_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p name w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_named client api :
    fntbl_entry client (impl_client_new_named api) -∗
    new_named_spec model runtime receiver owned_ref api -∗ new_named_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p name w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_dict client api :
    fntbl_entry client (impl_client_module_dict api) -∗
    module_dict_spec model runtime receiver live address api -∗ module_dict_spec model runtime receiver live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w m err Hm) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_field (file : bool) client api :
    fntbl_entry client ((if file then impl_client_module_file else impl_client_module_name) api) -∗
    field_object_spec model runtime receiver owned_ref (field file) api -∗
    field_object_spec model runtime receiver owned_ref (field file) client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    destruct file; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_bytes (file : bool) client api :
    fntbl_entry client ((if file then impl_client_file_bytes else impl_client_name_bytes) api) -∗
    field_bytes_spec model runtime receiver (field file) api -∗
    field_bytes_spec model runtime receiver (field file) client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    destruct file; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Corollary wp_name_after_creation client api p x name w s :
    initialized model w x name -> string_view (strings (codec_ops model)) w name s ->
    fntbl_entry client (impl_client_module_name api) -∗
    field_object_spec model runtime receiver owned_ref ModuleName api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ optional_ref owned_ref (Some name) v ∗ runtime w None }}.
  Proof.
    iIntros (Hm Hs) "Hfn Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply (wp_new_name _ _ _ _ _ _ _ _ _ s with "Hapi Hp Hw"); done.
  Qed.

  Lemma wp_private which client api :
    fntbl_entry client (match which with
      | DefinitionPtr => impl_client_module_def api
      | StatePtr => impl_client_module_state api end) -∗
    private_ptr_spec model runtime receiver which api -∗
    private_ptr_spec model runtime receiver which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w m err Hm) "Hp Hw".
    destruct which; iApply (wp_forward_ptr with "Hfn");
      iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_doc client api :
    fntbl_entry client (impl_client_set_doc api) -∗
    set_doc_spec model runtime receiver api -∗ set_doc_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] a w) "Ha Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_type client api :
    fntbl_entry client (impl_client_add_type api) -∗
    add_type_spec model runtime receiver api -∗ add_type_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x t w Ht) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_add mode client api :
    fntbl_entry client (add_client mode api) -∗
    module_add_spec model runtime receiver owned_ref mode api -∗
    module_add_spec model runtime receiver owned_ref mode client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p k q x key value w err Herr) "Hp Hk Hq Hw".
    have Hclient : add_client mode api = impl_client_add api by destruct mode; done.
    rewrite Hclient. iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" $! p k q x key value w err with "[] Hp Hk Hq Hw"). done.
  Qed.

  Lemma wp_add_int client api :
    fntbl_entry client (impl_client_add_int api) -∗
    add_int_spec model runtime receiver api -∗ add_int_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[p k] v] [[x key] n] w) "Ha Hw".
    iAssert ⌜val_to_Z v i64 = Some n⌝%I as %Hv.
    { iDestruct "Ha" as "(_ & _ & $)". }
    iApply (wp_forward [("receiver", PtrOp); ("key", PtrOp); ("value", IntOp i64)]
      client api [val_of_loc p; val_of_loc k; v] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_add_string client api :
    fntbl_entry client (impl_client_add_string api) -∗
    add_string_spec model runtime receiver api -∗ add_string_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[p k] q] a w) "Ha Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" with "Ha Hw").
  Qed.

  Local Definition consuming_post p k x key value w err (v : val) : iProp Σ :=
    (∃ out, ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1⌝ ∗
      receiver p x ∗ cstring k key ∗ emp ∗
      ∃ after, ⌜add model TakeAlways x key value w err out after⌝ ∗
        runtime after (pending_error out))%I.

  (* If the legacy operation fails, its caller must still release the
     value. The release may re-enter the runtime with an error pending. *)
  Theorem wp_add_owned client legacy dec :
    fntbl_entry client (impl_client_add_owned legacy dec) -∗
    module_add_spec model runtime receiver owned_ref TakeOnSuccess legacy -∗
    decref_spec runtime owned_ref (release_value model) dec -∗
    module_add_spec model runtime receiver owned_ref TakeAlways client.
  Proof.
    iIntros "#Hfn #Hlegacy #Hdec !>" (p k q x key value w err Herr) "Hp Hk Hq Hw".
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
        consuming_post p k x key value w err v)%I).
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
      iPoseProof ("Hlegacy" $! p k q x key value w err with "[] Hp Hk Hq Hw") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (status) "H".
      iDestruct "H" as (out Hstatus) "(Hp & Hk & Hq & H)".
      iDestruct "H" as (mid Hadded) "Hw".
      iApply (wp_int_eq _ _ _ _ 0); [exact Hstatus | apply (i2v_bool_Some false) |].
      iNext. iApply wps_if; first apply i2v_bool_Some.
      iAssert (a ↦|void*|)%I with "[Ha]" as "Ha".
      { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
      iAssert (b ↦|void*|)%I with "[Hb]" as "Hb".
      { iExists (val_of_loc k). iFrame. eauto using val_of_loc_n_length. }
      destruct out as [[]|e]; simpl.
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return. iFrame "Ha Hb". iSplitL "Hc".
        { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
        iExists (Returned tt). iFrame "Hp Hk". iSplit; first done.
        iSplitR; first done. iExists mid. iFrame.
        iPureIntro. eapply complete_legacy; [exact Hadded | by destruct value].
      + iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hc"); [by right | apply val_to_of_loc | exact Hc | apply val_of_loc_n_length |].
        iNext. iIntros (st3) "Hc". rewrite mem_cast_id_loc.
        iPoseProof ("Hdec" $! (val_of_loc q) value mid (Some e) with "Hq Hw") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (r) "H".
        iDestruct "H" as (after Hdrop) "Hw".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
        iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
        iApply wps_return. iFrame "Ha Hb". iSplitL "Hc".
        { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
        iExists (Raised e). iFrame "Hp Hk". iSplit; first done.
        iSplitR; first done. iExists after. iFrame.
        iPureIntro. eapply complete_legacy; [exact Hadded|]. by destruct value.
  Qed.
End Clients.
