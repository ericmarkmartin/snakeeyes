From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Modules.
From SnakeEyes.CAPI Require Import Binding Reference Modules.
From SnakeEyes.Examples.Modules Require Import Code Proof.
From SnakeEyes.CPython Require Import CheckedField ModuleCode ModuleFields ModuleRead.

Section Modules.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : module_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition dictionary_access check : iProp Σ :=
    (□ ∀ h x w d err, ⌜modules model w x = Some d⌝ -∗ receiver h x -∗ runtime w err -∗
      ∃ p, ⌜borrowed live address w (Some (namespace_dict d)) (val_of_loc p)⌝ ∗
        field_class check h true ∗ namespace_cell h p ∗
        (field_class check h true -∗ namespace_cell h p -∗ receiver h x ∗ runtime w err))%I.

  Definition private_access check which : iProp Σ :=
    (□ ∀ h x w d err, ⌜modules model w x = Some d⌝ -∗ receiver h x -∗ runtime w err -∗
      ∃ p, ⌜pointer_value (val_of_loc p) (module_ptr which d)⌝ ∗
        field_class check h true ∗ module_word h (private_field which) p ∗
        (field_class check h true -∗ module_word h (private_field which) p -∗
           receiver h x ∗ runtime w err))%I.

  Theorem wp_PyModule_GetDict check api file bad reader :
    fntbl_entry api (module_dict_impl check file bad reader) -∗
    field_checks check -∗ fntbl_entry reader impl__PyModule_GetDict -∗ dictionary_access check -∗
    module_dict_spec model runtime receiver live address api.
  Proof.
    iIntros "#Hapi #Hchecks #Hreader #Haccess !>" (h x w d err Hd) "Hh Hw".
    iDestruct ("Haccess" with "[//] Hh Hw") as (p Hp) "(Hclass & Hcell & Hclose)".
    iPoseProof (read_PyModule_GetDict _ _ _ _ _ h p with "Hapi Hchecks Hreader") as "#Hread".
    iApply ("Hread" with "[$Hclass $Hcell]"). iIntros "[Hclass Hcell]".
    iDestruct ("Hclose" with "Hclass Hcell") as "[Hh Hw]". by iFrame.
  Qed.

  Theorem wp_PyModule_private which check api bad reader :
    fntbl_entry api (private_impl which check bad reader) -∗
    field_checks check -∗ fntbl_entry reader (private_reader which) -∗ private_access check which -∗
    private_ptr_spec model runtime receiver which api.
  Proof.
    iIntros "#Hapi #Hchecks #Hreader #Haccess !>" (h x w d err Hd) "Hh Hw".
    iDestruct ("Haccess" with "[//] Hh Hw") as (p Hp) "(Hclass & Hcell & Hclose)".
    iPoseProof (read_module_private which _ _ _ _ h p with "Hapi Hchecks Hreader") as "#Hread".
    iApply ("Hread" with "[$Hclass $Hcell]"). iIntros "[Hclass Hcell]".
    iDestruct ("Hclose" with "Hclass Hcell") as "[Hh Hw]". iExists (module_ptr which d). by iFrame.
  Qed.

  Theorem wp_PyModule_GetDef check api bad reader :
    fntbl_entry api (private_impl DefinitionPtr check bad reader) -∗
    field_checks check -∗ fntbl_entry reader TypeModuleCode.impl__PyModule_GetDef -∗
    private_access check DefinitionPtr -∗ private_ptr_spec model runtime receiver DefinitionPtr api.
  Proof. apply (wp_PyModule_private DefinitionPtr). Qed.

  Theorem wp_PyModule_GetState check api bad reader :
    fntbl_entry api (private_impl StatePtr check bad reader) -∗
    field_checks check -∗ fntbl_entry reader TypeModuleCode.impl__PyModule_GetState -∗
    private_access check StatePtr -∗ private_ptr_spec model runtime receiver StatePtr api.
  Proof. apply (wp_PyModule_private StatePtr). Qed.

  Theorem wp_module_dict_client check client api file bad reader :
    fntbl_entry client (impl_client_module_dict api) -∗
    fntbl_entry api (module_dict_impl check file bad reader) -∗
    field_checks check -∗ fntbl_entry reader impl__PyModule_GetDict -∗ dictionary_access check -∗
    module_dict_spec model runtime receiver live address client.
  Proof.
    iIntros "Hclient Hapi Hchecks Hreader Haccess". iApply (wp_dict with "Hclient").
    by iApply (wp_PyModule_GetDict with "Hapi Hchecks Hreader Haccess").
  Qed.

  Theorem wp_module_private_client which check client api bad reader :
    fntbl_entry client (match which with
      | DefinitionPtr => impl_client_module_def api
      | StatePtr => impl_client_module_state api end) -∗
    fntbl_entry api (private_impl which check bad reader) -∗
    field_checks check -∗ fntbl_entry reader (private_reader which) -∗ private_access check which -∗
    private_ptr_spec model runtime receiver which client.
  Proof.
    iIntros "Hclient Hapi Hchecks Hreader Haccess". iApply (wp_private _ _ _ which with "Hclient").
    by iApply (wp_PyModule_private which with "Hapi Hchecks Hreader Haccess").
  Qed.
End Modules.
