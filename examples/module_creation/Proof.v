From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ModuleCreation.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward ExtensionDef ModuleCreation.
From SnakeEyes.Examples.ModuleCreation Require Import Code.

Local Open Scope string_scope.

Lemma declaration_layout (p : loc) :
  ly_size struct_PyModuleDef = 104%nat /\
  ly_size struct_PyModuleDef_Slot = 16%nat /\
  p at{struct_PyModuleDef}ₗ "m_name" = (p +ₗ 40) /\
  p at{struct_PyModuleDef}ₗ "m_doc" = (p +ₗ 48) /\
  p at{struct_PyModuleDef}ₗ "m_size" = (p +ₗ 56) /\
  p at{struct_PyModuleDef}ₗ "m_methods" = (p +ₗ 64) /\
  p at{struct_PyModuleDef}ₗ "m_slots" = (p +ₗ 72) /\
  p at{struct_PyModuleDef}ₗ "m_traverse" = (p +ₗ 80) /\
  p at{struct_PyModuleDef}ₗ "m_clear" = (p +ₗ 88) /\
  p at{struct_PyModuleDef}ₗ "m_free" = (p +ₗ 96) /\
  p at{struct_PyModuleDef_Slot}ₗ "value" = (p +ₗ 8) /\
  p at{struct_PyModuleDef_Slot}ₗ "slot" = p.
Proof. repeat split. change ((p +ₗ 0) = p). by rewrite shift_loc_0. Qed.

Section Clients.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : creation W O loc Fn E.
  Variable typ : loc.
  Variable env : profile Σ Fn.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Let create := create_api m typ env runtime owned.
  Let from_spec := from_spec_api m typ env runtime receiver owned.

  Lemma wp_create client api :
    fntbl_entry client (impl_client_create api) -∗ create api -∗ create client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d v n w [Hv Hinit]) "Hbase Hdecl Hw".
    iPoseProof ("Hapi" $! d v n w with "[] Hbase Hdecl Hw") as "H"; first done.
    iApply (wp_forward [("receiver", PtrOp); ("version", IntOp i32)] client api
      [val_of_loc d; v] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_from_spec client api :
    fntbl_entry client (impl_client_from_spec api) -∗ from_spec api -∗ from_spec client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d h v spec n w [Hv Hinit]) "Hbase Hdecl Hspec Hw".
    iPoseProof ("Hapi" $! d h v spec n w with "[] Hbase Hdecl Hspec Hw") as "H"; first done.
    iApply (wp_forward [("definition", PtrOp); ("spec", PtrOp); ("version", IntOp i32)]
      client api [val_of_loc d; val_of_loc h; v] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_create_stable client api :
    fntbl_entry client (impl_client_create_stable api) -∗
    create api -∗ create_stable m typ env runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d w Hinit) "Hbase Hdecl Hw".
    iPoseProof (wp_create_abi m typ env runtime owned api d w Hinit
      with "Hapi Hbase Hdecl Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_from_spec_stable client api :
    fntbl_entry client (impl_client_from_spec_stable api) -∗
    from_spec api -∗ from_spec_stable m typ env runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d h spec w Hinit) "Hbase Hdecl Hspec Hw".
    iPoseProof (wp_from_spec_abi m typ env runtime receiver owned api d h spec w Hinit
      with "Hapi Hbase Hdecl Hspec Hw") as "H".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply @wp_value.
    iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
