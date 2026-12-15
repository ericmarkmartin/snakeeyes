From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps Probe SequenceCheck
  GCNewCode GCType HashSlotCode MethodLookupFrame.

Local Open Scope string_scope.

Definition method_descriptor_bit : Z := 1 ≪ 17.

Definition descriptor_test env f :=
  Call (Val (ml_feature env))
    [receiver_type (ml_type env) (ml_result f); feature_bit_expr 17].

Definition getter_value env f :=
  (use{PtrOp} ((LValue (receiver_type (ml_type env) (ml_result f)))
    at{struct__typeobject} "tp_descr_get"))%E.

Lemma descriptor_layout :
  offset_of (sl_members struct__typeobject) "tp_hash" = Some 120%nat /\
  offset_of (sl_members struct__typeobject) "tp_descr_get" = Some 272%nat.
Proof. done. Qed.

Section Descriptor.
  Context `{!refinedcG Σ}.

  Definition getter_word t target :=
    ptr_field t struct__typeobject "tp_descr_get" (pointer target).

  Lemma read_descriptor_test env f r t flags :
    has_layout_loc (ml_result f) void* ->
    fntbl_entry (ml_type env) impl_Py_TYPE -∗
    fntbl_entry (ml_feature env) impl__PyType_HasFeature -∗
    reads_flag ((ml_result f ↦ val_of_loc r ∗ object_type r t) ∗ collector_flags t flags)
      (descriptor_test env f) (feature flags method_descriptor_bit).
  Proof.
    intros Hr. iIntros "#Htype #Hfeature !>" (Φ) "[Hobj Hflags] Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_receiver_type _ _ r t Hr with "Htype") as "#Hread".
    iApply ("Hread" with "Hobj"). iIntros "Hobj".
    rewrite /feature_bit_expr. wp_bind.
    iApply (wp_integer_cast _ _ 17); [done|done|]. iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ 1 17 method_descriptor_bit); [done|done|done|done|].
    iIntros (v Hv). iNext.
    iPoseProof (wp__PyType_HasFeature _ _ _ _ method_descriptor_bit
      ltac:(by eapply val_to_of_Z) with "Hfeature Hflags") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (test) "[Htest Hflags]".
    by iApply ("Hnext" with "Htest [$Hobj $Hflags]").
  Qed.

  Lemma read_getter env f r t target :
    has_layout_loc (ml_result f) void* ->
    fntbl_entry (ml_type env) impl_Py_TYPE -∗
    reads_ptr ((ml_result f ↦ val_of_loc r ∗ object_type r t) ∗ getter_word t target)
      (getter_value env f) (pointer target).
  Proof.
    iIntros (Hr) "Htype". rewrite /getter_value /LValue.
    iApply read_field; first by eexists. by iApply (read_receiver_type with "Htype").
  Qed.

  Lemma wps_record_unbound blocks Φ (c u : loc) (b : bool) s :
    has_layout_loc c void* -> c ↦ val_of_loc u -∗ u ↦|it_layout i32| -∗
    (⌜has_layout_loc u (it_layout i32)⌝ -∗ c ↦|void*| -∗
      u ↦ i2v (bool_to_Z b) i32 -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (!{PtrOp} (Val c) <-{IntOp i32} Val (i2v (bool_to_Z b) i32); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hc) "Hc Hu Hnext". wps_bind.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wps_store _ _ _ (IntOp i32) with "Hu"); first by destruct b.
    iIntros (Hu) "Hu". iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    by iApply ("Hnext" with "[] Hc Hu").
  Qed.
End Descriptor.
