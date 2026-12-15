From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Modules.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields CheckedField TypeModuleCode ModuleFields ModuleCode.

Local Open Scope string_scope.

Lemma namespace_layout :
  ly_size struct_moduleobject = 56%nat /\
  offset_of (sl_members struct_moduleobject) "md_dict" = Some 16%nat.
Proof. done. Qed.

(* The public contracts require a registered module. Their shared type
   guard rules out the error block before invoking the field reader. *)
Definition checked_module check (reader : loc) invalid : function := {|
  f_args := [("m", void*)]; f_local_vars := []; f_init := "#0";
  f_code := (
    <[ "#0" :=
      if{IntOp i32, Some "#1"}: BinOp (EqOp i32) (IntOp i32) (IntOp i32) (Val (i2v 0 i32))
        (Call (Val (field_typecheck check)) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} "m");
          &(Val (field_base check)) ])
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" := Return (Call (Val reader) [@{expr} use{PtrOp} "m" ]) ]> $
    <[ "#2" := invalid ]> $
    <[ "#3" := Goto "#1" ]> $∅)%E
|}.

Definition module_dict_impl check file bad reader :=
  impl_PyModule_GetDict (field_base check) file (field_typecheck check) bad reader.

Definition private_impl which check bad reader :=
  match which with
  | DefinitionPtr => impl_PyModule_GetDef
  | StatePtr => impl_PyModule_GetState
  end (field_base check) bad (field_typecheck check) reader.

Definition private_reader which :=
  match which with DefinitionPtr => impl__PyModule_GetDef | StatePtr => impl__PyModule_GetState end.
Definition private_field which : var_name :=
  match which with DefinitionPtr => "md_def" | StatePtr => "md_state" end.

Section Reader.
  Context `{!refinedcG Σ}.

  Definition namespace_cell p q := ptr_field p struct_moduleobject "md_dict" q.

  Lemma read_module_dictionary api p q :
    fntbl_entry api impl__PyModule_GetDict -∗
    reads_ptr (namespace_cell p q) (call_ptr api p) q.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hcell Hnext".
    iApply (wp_one_local "mod" "dict" with "Hfn"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Hread". iPoseProof (read_cast with "Hread") as "#Hcast".
    iPoseProof (read_field _ _ _ struct_moduleobject "md_dict" q ltac:(by eexists)
      with "Hcast") as "#Hget".
    wps_bind. iApply ("Hget" with "[$Ha $Hcell]"). iIntros "[Ha Hcell]".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". wps_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb"). by iApply "Hnext".
  Qed.

  Lemma read_checked_module check api reader invalid h p P :
    fntbl_entry api (checked_module check reader invalid) -∗
    field_checks check -∗ reads_ptr P (call_ptr reader h) p -∗
    reads_ptr (field_class check h true ∗ P) (call_ptr api h) p.
  Proof.
    iIntros "#Hfn #Hchecks #Hread !>" (Φ) "[Hclass HP] Hnext".
    iApply (wp_pointer_blocks "m" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto; first by rewrite /pointer_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_field_guard _ _ h true Ha with "Hchecks") as "#Hguard".
    iApply ("Hguard" with "[$Ha $Hclass]"). iIntros (v Hv) "[Ha Hclass]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    do 2 (iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext];
      rewrite /subst_stmt /subst_l /subst /=).
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply ("Hread" with "HP"). iIntros "HP". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("Hnext" with "[$Hclass $HP]").
  Qed.

  Lemma read_PyModule_GetDict check api file bad reader h p :
    fntbl_entry api (module_dict_impl check file bad reader) -∗
    field_checks check -∗ fntbl_entry reader impl__PyModule_GetDict -∗
    reads_ptr (field_class check h true ∗ namespace_cell h p) (call_ptr api h) p.
  Proof.
    iIntros "Hapi Hchecks Hreader".
    iApply (read_checked_module check _ _ _ _ _ _ with "Hapi Hchecks").
    by iApply read_module_dictionary.
  Qed.

  Lemma read_module_private which check api bad reader h p :
    fntbl_entry api (private_impl which check bad reader) -∗
    field_checks check -∗ fntbl_entry reader (private_reader which) -∗
    reads_ptr (field_class check h true ∗ module_word h (private_field which) p) (call_ptr api h) p.
  Proof.
    iIntros "Hapi Hchecks Hreader". destruct which.
    - iApply (read_checked_module check _ _ _ _ _ _ with "Hapi Hchecks"). by iApply read_module_def.
    - iApply (read_checked_module check _ _ _ _ _ _ with "Hapi Hchecks"). by iApply read_module_state.
  Qed.
End Reader.
