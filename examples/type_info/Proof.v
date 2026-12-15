From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TypeInfo.
From SnakeEyes.CAPI Require Import Unary Binary Nullary Forward Indexed Stack Branch
  Reference Observation TypeInfo.
From SnakeEyes.Examples.TypeInfo Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable definition_ref : loc -> iProp Σ.

  Lemma wp_type_slot client api :
    fntbl_entry client (impl_client_type_slot api) -∗ slot_api model runtime receiver api -∗
    slot_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p v] [cls i] w Hcls) "[Hp %Hv] Hw".
    iApply (wp_forward_int i32 _ _ _ _ i _ Hv with "Hfn").
    iApply ("Hapi" $! (p,v) (cls,i) w with "[] [$Hp] Hw"); done.
  Qed.

  Lemma wp_type_module client api :
    fntbl_entry client (impl_client_type_module api) -∗
    module_api model runtime receiver live address api -∗
    module_api model runtime receiver live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls w Hcls) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_type_by_def client api :
    fntbl_entry client (impl_client_type_module_by_def api) -∗
    by_def_api model runtime receiver live address definition_ref api -∗
    by_def_api model runtime receiver live address definition_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p d] a w Hcls) "Hp Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" $! (p,d) a w with "[] Hp Hw"). done.
  Qed.

  Lemma wp_type_state client api :
    fntbl_entry client (impl_client_type_state api) -∗ state_api model runtime receiver api -∗
    state_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls w Hcls) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_type_data client api :
    fntbl_entry client (impl_client_type_data api) -∗ data_api model runtime receiver api -∗
    data_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x cls ext w err Hext) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_type_data_size client api :
    fntbl_entry client (impl_client_type_data_size api) -∗ size_api model runtime receiver api -∗
    size_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls ext w err Hext) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_modified client api :
    fntbl_entry client (impl_client_modified api) -∗ modified_api model runtime receiver api -∗
    modified_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls w Hcls) "Hp Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_clear_cache client api :
    fntbl_entry client (impl_client_clear_cache api) -∗ clear_api model runtime api -∗
    clear_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w err) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Theorem wp_type_module_ref client get retain p cls w :
    usable model w cls ->
    fntbl_entry client (impl_client_type_module_ref get retain) -∗
    module_api model runtime receiver live address get -∗
    xnewref_spec runtime owned live address retain -∗ receiver p cls -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p cls ∗ ∃ out after,
      ⌜type_module model Direct cls w out after⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hcls) "Hfn #Hget Hretain Hp Hw".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof ("Hget" with "[] Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (borrow) "[Hp H]".
    iDestruct "H" as (out after Hstep Hborrow) "Hw".
    iPoseProof (wp_promote_borrowed _ _ _ _ _ _ _ _ Hborrow with "Hretain Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "[_ Hr]". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iFrame "Ha Hp". iExists out, after. by iFrame.
  Qed.

  (* Locating the extension does not grant read access by itself. *)
  Definition initial (p : loc) ext frac byte : iProp Σ :=
    ((p +ₗ data_offset type_alignment ext) ↦{frac} [MByte byte None])%I.

  Theorem wp_data_initial client get p q x cls ext w err frac byte :
    extended_instance model w x cls ext ->
    fntbl_entry client (impl_client_data_initial get) -∗ data_api model runtime receiver get -∗
    receiver p x -∗ receiver q cls -∗ runtime w err -∗ initial p ext frac byte -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v u8 = Some (byte_val byte)⌝ ∗
      receiver p x ∗ receiver q cls ∗ runtime w err ∗ initial p ext frac byte }}.
  Proof.
    iIntros (Hext) "Hfn #Hget Hp Hq Hw Hbyte".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /LValue /=. wps_bind. wp_bind. iApply wp_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st') "Hb". rewrite mem_cast_id_loc.
    iPoseProof ("Hget" $! p q x cls ext w err with "[] Hp Hq Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hp & Hq & Hw)".
    destruct Hv as [Hv _]. iApply (wp_cast_loc _ _ _); first exact Hv. iNext.
    iApply (wp_deref with "Hbyte"); [by right|exact Hv|by apply has_layout_loc_1|done|].
    iNext. iIntros (st'') "Hbyte".
    have Hvalue : val_to_Z [MByte byte None] u8 = Some (byte_val byte) by done.
    rewrite (mem_cast_id_int _ _ _ Hvalue). iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Clients.
