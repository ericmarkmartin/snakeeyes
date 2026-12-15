From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck GCNewCode GCType TypeModuleCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma module_layouts :
  ly_size struct__typeobject = 416%nat /\ ly_size struct_heaptype = 928%nat /\
  ly_size struct_moduleobject = 56%nat /\
  offset_of (sl_members struct__typeobject) "tp_name" = Some 24%nat /\
  offset_of (sl_members struct__typeobject) "tp_mro" = Some 344%nat /\
  offset_of (sl_members struct_heaptype) "ht_module" = Some 888%nat /\
  offset_of (sl_members struct_moduleobject) "md_def" = Some 24%nat /\
  offset_of (sl_members struct_moduleobject) "md_state" = Some 32%nat.
Proof. done. Qed.

Definition heap_test (test : loc) e :=
  BinOp (EqOp i32) (IntOp i32) (IntOp i32) (i2v 0 i32)
    (Call (Val test) [e; feature_bit_expr 9]).

Definition module_reader field :=
  unary_function "mod" (Return (use{PtrOp} ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} ("mod")))
    at{struct_moduleobject} field)))%E.

Section Fields.
  Context `{!refinedcG Σ}.

  Definition module_link h p := ptr_field h struct_heaptype "ht_module" p.
  Definition module_word p field result := ptr_field p struct_moduleobject field result.
  Definition module_order h mro := ptr_field h struct__typeobject "tp_mro" mro.

  Lemma wp_heap_mask : ⊢ WP feature_bit_expr 9 {{ v, ⌜val_to_Z v u64 = Some 512⌝ }}.
  Proof.
    rewrite /feature_bit_expr. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 9 u64) 9); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 1 9 512); [done|done|done|done|].
    iIntros (v Hv). iNext. iPureIntro. by eapply val_to_of_Z.
  Qed.

  (* Both the initial class and each MRO entry use this test. *)
  Lemma read_static_type P e h flags test :
    fntbl_entry test impl__PyType_HasFeature -∗ reads_ptr P e h -∗
    reads_flag (P ∗ collector_flags h flags) (heap_test test e) (negb (feature flags 512)).
  Proof.
    iIntros "#Htest #Hread !>" (Φ) "[HP Hflags] Hnext".
    rewrite /heap_test. iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hread" with "HP"). iIntros "HP". iApply (wp_wand with "[]"); first iApply wp_heap_mask.
    iIntros (u Hu). iPoseProof (wp__PyType_HasFeature test h flags u _ Hu
      with "Htest Hflags") as "Hcall". iApply (wp_wand with "Hcall").
    iIntros (r) "[%Hr Hflags]".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z (feature flags 512))); [done|done|]. iNext.
    iApply ("Hnext" with "[] [$HP $Hflags]"). rewrite i2v_bool_Some.
    by destruct (feature flags 512).
  Qed.

  Lemma read_module_link a h p :
    has_layout_loc a void* ->
    ⊢ reads_ptr (a ↦ val_of_loc h ∗ module_link h p)
      (use{PtrOp} ((use{PtrOp} (Val a)) at{struct_heaptype} "ht_module"))%E p.
  Proof.
    intros Ha. iApply read_field; first by eexists. by iApply read_local.
  Qed.

  Lemma read_module_word api p field result :
    is_Some (index_of (sl_members struct_moduleobject) field) ->
    fntbl_entry api (module_reader field) -∗
    reads_ptr (module_word p field result) (call_ptr api p) result.
  Proof.
    iIntros (Hfield) "#Hfn !>". iIntros (Φ) "Hcell Hnext".
    iApply (wp_unary with "Hfn"). iIntros (a Q Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iPoseProof (read_field _ _ _ _ _ result Hfield with "Hcast") as "#Hget".
    wps_bind. iApply ("Hget" with "[$Ha $Hcell]"). iIntros "[Ha Hcell]". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). by iApply "Hnext".
  Qed.

  Lemma read_module_state api p state :
    fntbl_entry api impl__PyModule_GetState -∗
    reads_ptr (module_word p "md_state" state) (call_ptr api p) state.
  Proof. by iIntros "Hfn"; iApply (read_module_word _ _ "md_state" _ ltac:(by eexists) with "Hfn"). Qed.

  Lemma read_module_def api p def :
    fntbl_entry api impl__PyModule_GetDef -∗
    reads_ptr (module_word p "md_def" def) (call_ptr api p) def.
  Proof. by iIntros "Hfn"; iApply (read_module_word _ _ "md_def" _ ltac:(by eexists) with "Hfn"). Qed.

  Lemma read_lookup_mro api h mro :
    fntbl_entry api impl_lookup_tp_mro -∗ reads_ptr (module_order h mro) (call_ptr api h) mro.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hcell Hnext".
    iApply (wp_unary with "Hfn"). iIntros (a Q Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a h Ha) as "#Hread".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_mro" mro ltac:(by eexists)
      with "Hread") as "#Hget".
    wps_bind. iApply ("Hget" with "[$Ha $Hcell]"). iIntros "[Ha Hcell]". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). by iApply "Hnext".
  Qed.
End Fields.
