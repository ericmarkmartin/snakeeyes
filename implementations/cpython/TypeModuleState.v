From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules TypeInfo.
From SnakeEyes.CAPI Require Import Unary Binding Observation Reference Stack Branch TypeInfo.
From SnakeEyes.Examples.TypeInfo Require Import Code Proof.
From SnakeEyes.CPython Require Import Fields GCNewCode ReferenceWrappers Thread TypeModuleCode
  ModuleFields ModuleError TypeModule.

Local Open Scope string_scope.

Section State.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition module_state_access : iProp Σ :=
    (□ ∀ h cls m w, ⌜usable model w cls⌝ -∗ ⌜origin model w cls = Some m⌝ -∗
      receiver h cls -∗ runtime w None -∗
      ∃ d p, ⌜modules (registry model) w m = Some d⌝ ∗
        ⌜pointer_value (val_of_loc p) (Modules.state d)⌝ ∗ module_word (address w m) "md_state" p ∗
        (module_word (address w m) "md_state" p -∗ receiver h cls ∗ runtime w None))%I.

  Lemma module_origin cls w m after :
    type_module model Direct cls w (Returned m) after ->
    origin model w cls = Some m ∧ after = w.
  Proof.
    rewrite /type_module /find_module. destruct (origin model w cls) as [m'|].
    - intros [[= ->] ->]. done.
    - by intros (e & He & _).
  Qed.

  (* A null module from PyType_GetModule propagates the exception.
     A null md_state in a valid module is a successful result. *)
  Theorem wp_PyType_GetModuleState api get read :
    fntbl_entry api (impl_PyType_GetModuleState get read) -∗
    module_api model runtime receiver live address get -∗
    fntbl_entry read impl__PyModule_GetState -∗ module_state_access -∗
    state_api model runtime receiver api.
  Proof.
    iIntros "#Hapi #Hget #Hread #Haccess !>" (h cls w Hcls) "Hh Hw".
    iApply (wp_one_local "type" "m" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". module_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof ("Hget" $! h cls w with "[] Hh Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hh Hpost]".
    iDestruct "Hpost" as (out after Hstep Hv) "Hw".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    destruct out as [m|e].
    - destruct (module_origin _ _ _ _ Hstep) as [Horigin ->].
      destruct Hv as (_ & Hv & Hnz).
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last by rewrite Hnull in Hnz.
      iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
      iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iDestruct ("Haccess" $! h cls m w with "[//] [//] Hh Hw") as
        (d p Hd Hp) "[Hstate Hclose]".
      iDestruct (field_bounds with "Hstate") as "#Hbnd".
      iApply (wp_test_nonnull with "Hbnd").
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. module_jump. module_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (read_module_state read (address w m) p with "Hread") as "#Hload".
      iApply ("Hload" with "Hstate"). iIntros "Hstate". iApply wps_return.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iDestruct ("Hclose" with "Hstate") as "[Hh Hw]". iFrame "Ha Hb Hh".
      iExists (Returned (Modules.state d)), w. iSplit.
      { iPureIntro. exists (Returned m), w. split; first done. by exists d. }
      by iFrame.
    - change (val_to_loc v = Some NULL_loc) in Hv.
      iApply (wps_store _ _ _ PtrOp with "Hb"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      module_jump. iApply wps_return. iPoseProof (forget_reference _ _ _ Hb Hv with "Hb") as "Hb".
      iFrame "Ha Hb Hh". iExists (Raised e), after. iSplit.
      { iPureIntro. by exists (Raised e), after. }
      iSplit; first by iPureIntro; apply val_to_of_loc. done.
  Qed.

  Theorem wp_module_client client api env test :
    fntbl_entry client (impl_client_type_module api) -∗
    fntbl_entry api (get_module_impl env test) -∗ fntbl_entry test impl__PyType_HasFeature -∗
    origin_access model runtime receiver live address -∗
    module_error_spec model runtime receiver env StaticClass -∗
    module_error_spec model runtime receiver env MissingModule -∗
    module_api model runtime receiver live address client.
  Proof.
    iIntros "Hclient Hapi Htest Haccess Hstatic Hmissing". iApply (wp_type_module with "Hclient").
    by iApply (wp_PyType_GetModule with "Hapi Htest Haccess Hstatic Hmissing").
  Qed.

  Theorem wp_module_state_client client api get read env test :
    fntbl_entry client (impl_client_type_state api) -∗
    fntbl_entry api (impl_PyType_GetModuleState get read) -∗
    fntbl_entry get (get_module_impl env test) -∗ fntbl_entry test impl__PyType_HasFeature -∗
    fntbl_entry read impl__PyModule_GetState -∗
    origin_access model runtime receiver live address -∗
    module_error_spec model runtime receiver env StaticClass -∗
    module_error_spec model runtime receiver env MissingModule -∗
    module_state_access -∗ state_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hapi Hget Htest Hread Haccess Hstatic Hmissing Hstate".
    iApply (wp_type_state with "Hclient").
    iApply (wp_PyType_GetModuleState with "Hapi [Hget Htest Haccess Hstatic Hmissing] Hread Hstate").
    by iApply (wp_PyType_GetModule with "Hget Htest Haccess Hstatic Hmissing").
  Qed.
End State.
