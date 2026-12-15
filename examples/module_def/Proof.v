From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ModuleDef.
From SnakeEyes.CAPI Require Import Unary Stack Ssize ModuleDef.
From SnakeEyes.Examples.ModuleDef Require Import Code.

Local Open Scope string_scope.

Lemma module_layout (p : loc) :
  ly_size struct_PyModuleDef = 104%nat /\
  ly_size struct_PyModuleDef_Base = 40%nat /\
  p at{struct_PyModuleDef}ₗ "m_base" = p /\
  p at{struct_PyModuleDef_Base}ₗ "m_index" = (p +ₗ 24) /\
  p at{struct_PyModuleDef}ₗ "m_slots" = (p +ₗ 72).
Proof. repeat split; change ((p +ₗ 0) = p); by rewrite shift_loc_0. Qed.

Local Lemma base_field : is_Some (index_of (sl_members struct_PyModuleDef) "m_base").
Proof. by eexists. Qed.
Local Lemma index_field : is_Some (index_of (sl_members struct_PyModuleDef_Base) "m_index").
Proof. by eexists. Qed.

Local Opaque struct_PyModuleDef struct_PyModuleDef_Base.

Section Clients.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable m : numbering W loc.
  Variable typ : loc.
  Variable runtime : W -> option E -> iProp Σ.

  Lemma wp_init client api :
    fntbl_entry client (impl_client_init api) -∗
    init_api m typ runtime api -∗ init_api m typ runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d w saved Hcan) "Hd Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hd Hw").
  Qed.

  Lemma wp_repeat client api :
    fntbl_entry client (impl_client_repeat api) -∗
    init_api m typ runtime api -∗ init_api m typ runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d w saved Hcan) "Hd Hw".
    iPoseProof (wp_repeat_calls m typ runtime api d w saved Hcan with "Hapi Hd Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_index client api d w saved :
    can_init m (max_int ssize_t) d w ->
    fntbl_entry client (impl_client_index api) -∗ init_api m typ runtime api -∗
    header m typ w d -∗ runtime w saved -∗
    WP call_ptr client d {{ indexed m typ runtime d w saved }}.
  Proof.
    iIntros (Hcan) "Hfn Hapi Hd Hw".
    iPoseProof (wp_index_call m typ runtime api d w saved Hcan with "Hapi Hd Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "H"). iIntros (z) "H".
    iDestruct "H" as (after (Hinit & Hpositive & Hindex)) "[(#Hbounds & Hhead & Hn) Hw]".
    iDestruct "Hn" as (v [Halign Hv]) "Hn".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    destruct (module_layout d) as (Hsize & Hsmall & Hbase & Hfield & _).
    iAssert (loc_in_bounds d (ly_size struct_PyModuleDef)) as "#Hfull".
    { by rewrite Hsize. }
    wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_get_member _ (val_of_loc d) d struct_PyModuleDef "m_base" with "Hfull");
      [apply val_to_of_loc|exact base_field|].
    iNext. rewrite Hbase.
    iAssert (loc_in_bounds d (ly_size struct_PyModuleDef_Base)) as "#Hbase".
    { rewrite Hsmall. iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
    wp_bind. iApply (wp_get_member _ (val_of_loc d) d struct_PyModuleDef_Base "m_index" with "Hbase");
      [apply val_to_of_loc|exact index_field|].
    iNext. rewrite Hfield.
    iApply (wp_int_local _ _ _ _ _ Halign Hv with "Hn"). iIntros "Hn".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplit; first by rewrite -Hindex.
    iExists after. iFrame "Hw". iSplit; first done.
    rewrite /header. iFrame "Hbounds Hhead". iExists v. by iFrame.
  Qed.
End Clients.
