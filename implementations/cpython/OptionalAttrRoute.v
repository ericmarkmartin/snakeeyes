From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck FeatureSizes
  OptionalAttrCode OptionalAttrSlot OptionalAttrFrame.
Require SnakeEyes.CPython.ProtocolCode.

Local Open Scope string_scope.

Section Route.
  Context `{!refinedcG Σ}.

  Definition attr_header p q t target :=
    (object_type p t ∗ has_feature q 28 ∗ getattro_slot t target)%I.

  Definition attr_checks e :=
    (fntbl_entry (oa_type e) ProtocolCode.impl_Py_TYPE ∗
     fntbl_entry (oa_feature e) ProtocolCode.impl_PyType_HasFeature)%I.

  (* The slot read precedes all attribute callbacks. Each branch
     gets its type and slot permissions back, so a reentrant getter
     may replace this method before the next lookup. *)
  Lemma wps_attr_route e f p q t target Φ :
    has_layout_loc (av_receiver f) void* -> has_layout_loc (av_name f) void* ->
    attr_checks e -∗ attr_header p q t target -∗
    av_receiver f ↦ val_of_loc p -∗ av_name f ↦ val_of_loc q -∗ av_type f ↦|void*| -∗
    (⌜has_layout_loc (av_type f) void*⌝ -∗ attr_header p q t target -∗
      av_receiver f ↦ val_of_loc p -∗ av_name f ↦ val_of_loc q -∗ av_type f ↦ val_of_loc t -∗
      WPs Goto (if bool_decide (target = oa_generic e) then "#29" else "#36")
        {{ attr_blocks e f, Φ }}) -∗
    WPs Goto "#0" {{ attr_blocks e f, Φ }}.
  Proof.
    iIntros (Ha Hb) "[#Htype #Hfeature] (Hobj & Hname & Hslot) Ha Hb Ht Hnext".
    attr_jump. wps_bind.
    iPoseProof (read_receiver_type _ _ p t Ha with "Htype") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
    iIntros (Ht) "Ht". wps_bind.
    iPoseProof (read_lacks_feature _ _ 28 q _ ltac:(done) ltac:(done) ltac:(done) Hb
      with "Htype Hfeature") as "#Htest".
    iApply ("Htest" with "[$Hb $Hname]"). iIntros (v Hv) "[Hb Hname]".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. attr_jump. attr_jump.
    wps_bind. iPoseProof (test_getattro _ t target (oa_generic e) Ht) as "#Hcompare".
    iApply ("Hcompare" with "[$Ht $Hslot]"). iIntros (u Hu) "[Ht Hslot]".
    iPoseProof ("Hnext" with "[//] [$Hobj $Hname $Hslot] Ha Hb Ht") as "Hnext".
    destruct (bool_decide (target = oa_generic e)).
    - by iApply (wps_if _ _ _ _ _ _ _ 1).
    - by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.
End Route.
