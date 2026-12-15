From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Modules TypeInfo.
From SnakeEyes.CAPI Require Import Unary Binding.
From SnakeEyes.Examples.Modules Require Import Code.
From SnakeEyes.Examples.TypeInfo Require Import Code.
From SnakeEyes.CPython Require Import CheckedField GCNewCode TypeModuleCode TypeModule
  TypeModuleProfile ModuleRead.

Section State.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* Follow two generated clients through their different public APIs.
     Both paths read the very same md_state cell and return its permission. *)
  Theorem wp_same_module_state type_client type_api get read env test
      mod_client mod_api check bad h cls m p d w :
    usable model w cls -> known_module model live address cls m p d w ->
    fntbl_entry type_client (impl_client_type_state type_api) -∗
    fntbl_entry type_api (impl_PyType_GetModuleState get read) -∗
    fntbl_entry get (get_module_impl env test) -∗ fntbl_entry test impl__PyType_HasFeature -∗
    fntbl_entry read impl__PyModule_GetState -∗
    fntbl_entry mod_client (impl_client_module_state mod_api) -∗
    fntbl_entry mod_api (private_impl StatePtr check bad read) -∗ field_checks check -∗
    known_module_fields p d h -∗ field_class check p true -∗
    WP call_ptr type_client h {{ r, WP call_ptr mod_client p {{ s,
      ⌜val_to_loc r = val_to_loc s⌝ ∗ ⌜pointer_value s (Modules.state d)⌝ ∗
      known_module_fields p d h ∗ field_class check p true }} }}.
  Proof.
    iIntros (Hcls Hm) "Htc Htype Hget Htest #Hread Hmc Hmod Hchecks Hfields Hclass".
    iPoseProof (wp_known_module_state model live address cls m p d _ _ _ _ _ _ h w Hcls Hm
      with "Htc Htype Hget Htest Hread Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hfields]".
    iDestruct "Hfields" as (flags s Hflags) "(Hflags & Hlink & %Hs & Hstate)".
    iApply (wp_forward_ptr with "Hmc").
    iPoseProof (read_module_private StatePtr check _ _ _ p s with "Hmod Hchecks Hread") as "#Hload".
    iApply ("Hload" with "[$Hclass $Hstate]"). iIntros "[Hclass Hstate]".
    iFrame "Hclass". iSplit.
    { iPureIntro. rewrite /pointer_value in Hr Hs. destruct (Modules.state d); by intuition congruence. }
    iSplit; first done. iExists flags, s. by iFrame.
  Qed.
End State.
