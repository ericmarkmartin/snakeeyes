From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Unary Binary TypeInfo.
From SnakeEyes.Examples.TypeInfo Require Import Code Proof.
From SnakeEyes.CPython Require Import TypeDataCode TypeFields TypeExtent.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition extension_fields : iProp Σ :=
    (□ ∀ h cls ext w err, ⌜usable model w cls ∧ reserved model w cls = Some ext⌝ -∗
       receiver h cls -∗ runtime w err -∗
       measured_base h (base_size ext) ∗ measured_size h (extended_size type_alignment ext) ∗
       (measured_base h (base_size ext) -∗ measured_size h (extended_size type_alignment ext) -∗
         receiver h cls ∗ runtime w err))%I.

  Definition extension_space : iProp Σ :=
    (□ ∀ p x cls ext w err, ⌜extended_instance model w x cls ext⌝ -∗
       receiver p x -∗ runtime w err -∗ instance_space p ext ∗ receiver p x ∗ runtime w err)%I.

  Theorem wp_PyObject_GetTypeData api align :
    fntbl_entry api (impl_PyObject_GetTypeData align) -∗ fntbl_entry align impl__align_up -∗
    extension_fields -∗ extension_space -∗ data_api model runtime receiver api.
  Proof.
    iIntros "#Hapi #Halign #Hfields #Hspace !>" (p h x cls ext w err Hext) "Hp Hh Hw".
    iDestruct ("Hspace" $! p x cls ext w err with "[//] Hp Hw") as "(#Hb & Hp & Hw)".
    iDestruct ("Hfields" $! h cls ext w err with "[] Hh Hw") as "(Hbase & Hsize & Hback)".
    { iPureIntro. destruct Hext as [? [? _]]. done. }
    iPoseProof (wp_data_location with "Hapi Halign Hb Hbase") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[$ Hbase]". iFrame "Hp".
    by iApply ("Hback" with "Hbase Hsize").
  Qed.

  Theorem wp_PyType_GetTypeDataSize api align :
    fntbl_entry api (impl_PyType_GetTypeDataSize align) -∗ fntbl_entry align impl__align_up -∗
    extension_fields -∗ size_api model runtime receiver api.
  Proof.
    iIntros "#Hapi #Halign #Hfields !>" (h cls ext w err Hext) "Hh Hw".
    iDestruct ("Hfields" $! h cls ext w err with "[//] Hh Hw") as "(Hbase & Hsize & Hback)".
    have Hpos : 0 ≤ extended_size type_alignment ext.
    { have Hb := base_valid ext. have Hreq := requested_valid ext.
      have Hbase := padded_bounds type_alignment (base_size ext) ltac:(done).
      have Hsize := padded_bounds type_alignment (requested ext) ltac:(done).
      rewrite /extended_size /data_offset /data_size. lia. }
    iPoseProof (wp_available_size _ _ _ _ _ Hpos with "Hapi Halign Hsize Hbase") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(%Hr & Hsize & Hbase)".
    rewrite extension_available in Hr. iExists (data_size type_alignment ext).
    iSplit; first done. iSplit; first done. by iApply ("Hback" with "Hbase Hsize").
  Qed.

  Theorem wp_data_client client api align :
    fntbl_entry client (impl_client_type_data api) -∗
    fntbl_entry api (impl_PyObject_GetTypeData align) -∗ fntbl_entry align impl__align_up -∗
    extension_fields -∗ extension_space -∗ data_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hapi Halign Hfields Hspace". iApply (wp_type_data with "Hclient").
    by iApply (wp_PyObject_GetTypeData with "Hapi Halign Hfields Hspace").
  Qed.

  Theorem wp_data_size_client client api align :
    fntbl_entry client (impl_client_type_data_size api) -∗
    fntbl_entry api (impl_PyType_GetTypeDataSize align) -∗ fntbl_entry align impl__align_up -∗
    extension_fields -∗ size_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hapi Halign Hfields". iApply (wp_type_data_size with "Hclient").
    by iApply (wp_PyType_GetTypeDataSize with "Hapi Halign Hfields").
  Qed.
End API.
