From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import OptionalAttrCode OptionalAttrFrame OptionalAttrSlot
  OptionalAttrRoute OptionalAttrExit.

Local Open Scope string_scope.

Definition attr_dict e (p q : loc) :=
  Call (Val (oa_get_dict e)) [Val p; Val q; Val NULL_loc; Val (i2v 1 i32)].

Section Attribute.
  Context `{!refinedcG Σ}.

  Definition attr_generic e p q (Φ : loc -> val -> iProp Σ) :=
    (WP attr_dict e p q {{ v, ∃ x, ⌜v = val_of_loc x⌝ ∗ attr_outcome e x (Φ x) }})%I.

  Definition attr_output (slot : loc) (Φ : loc -> val -> iProp Σ) v :=
    (∃ x, slot ↦ val_of_loc x ∗ Φ x v)%I.

  (* The suppress flag is exactly one. This gives the generic
     attribute walker a chance to clear a matching exception. It may
     also return a null pointer with a different exception pending. *)
  Lemma wps_attr_generic e f p q slot Φ :
    has_layout_loc (av_receiver f) void* -> has_layout_loc (av_name f) void* ->
    has_layout_loc (av_result f) void* ->
    av_receiver f ↦ val_of_loc p -∗ av_name f ↦ val_of_loc q -∗
    av_result f ↦ val_of_loc slot -∗ av_type f ↦|void*| -∗ attr_scratch f -∗
    slot ↦|void*| -∗ attr_generic e p q Φ -∗
    WPs Goto "#29" {{ attr_blocks e f, attr_post f (attr_output slot Φ) }}.
  Proof.
    iIntros (Ha Hb Hc) "Ha Hb Hc Ht Hscratch Hslot Hget". attr_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "Hget"). iIntros (v) "H". iDestruct "H" as (x ->) "Hnext".
    set vx := val_of_loc x. wps_bind. subst vx.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (wps_attr_output e f slot x (Φ x) Hc with "Hc Hslot Hnext") as "Hend".
    iApply (wps_wand with "Hend"). iIntros (ret) "(Hc & Hslot & Hout)".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iFrame "Ha Hb Hc Ht Hscratch". iExists x. by iFrame.
  Qed.

  (* The caller only needs to establish the generic slot and Unicode
     name at entry. Both loans are returned before running any user
     code inside _PyObject_GenericGetAttrWithDict. *)
  Theorem wp_PyObject_GetOptionalAttr_generic e (api p q t slot : loc) Φ :
    fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗
    attr_header p q t (oa_generic e) -∗ slot ↦|void*| -∗
    (attr_header p q t (oa_generic e) -∗ attr_generic e p q Φ) -∗
    WP Call (Val api) [Val p; Val q; Val slot] {{ attr_output slot Φ }}.
  Proof.
    iIntros "Hfn Hchecks Hheader Hslot Hget".
    iApply (wp_attr_frame with "Hfn"). iIntros (f Ha Hb Hc) "Ha Hb Hc Ht Hscratch".
    iApply (wps_attr_route e f p q t _ _ Ha Hb with "Hchecks Hheader Ha Hb Ht").
    iIntros (Ht) "Hheader Ha Hb Ht". rewrite bool_decide_true; last done.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    by iApply (wps_attr_generic _ _ _ _ _ _ Ha Hb Hc
      with "Ha Hb Hc Ht Hscratch Hslot (Hget Hheader)").
  Qed.
End Attribute.
