From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import ReferenceWrappers OptionalAttrCode OptionalAttrFrame
  OptionalAttrSlot OptionalAttrRoute OptionalAttr OptionalAttrCustom OptionalAttrFilter.

Local Open Scope string_scope.

Section Callback.
  Context `{!refinedcG Σ}.

  Definition attr_checked e x (Φ : val -> iProp Σ) :=
    (wp_if_precond x ∗ if decide (x = NULL_loc) then attr_filter e Φ else Φ (i2v 1 i32))%I.

  Lemma wps_attr_checked e f slot x Φ :
    has_layout_loc (av_result f) void* ->
    av_result f ↦ val_of_loc slot -∗ slot ↦|void*| -∗ attr_checked e x Φ -∗
    WPs (Val slot <-{PtrOp} Val x; Goto "#3")
      {{ attr_blocks e f, λ v, av_result f ↦|void*| ∗ slot ↦ val_of_loc x ∗ Φ v }}.
  Proof.
    iIntros (Hc) "Hc Hslot [Htest Hnext]".
    iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
    iIntros (Hslot) "Hslot". attr_jump. wps_bind. iApply wp_left_operand. wp_bind.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_reference_test _ _ _ (val_to_of_loc x) with "Htest").
    destruct (decide (x = NULL_loc)) as [->|Hnz].
    - rewrite bool_decide_false; last naive_solver.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. attr_jump.
      iPoseProof (wps_attr_filter e f Φ with "Hnext") as "Hret".
      iApply (wps_wand with "Hret"). by iIntros (v) "HΦ"; iFrame.
    - rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. attr_jump. iApply wps_return.
      by iFrame.
  Qed.

  Definition attr_invoke e target p q (Φ : loc -> val -> iProp Σ) :=
    (WP call_pair (fn_loc target) p q {{ v,
      ∃ x, ⌜v = val_of_loc x⌝ ∗ attr_checked e x (Φ x) }})%I.

  (* The callback receives all object and header permissions after the
     last read of tp_getattro. It can rebind the slot or change classes. *)
  Lemma wps_attr_invoke e f p q slot t target Φ :
    has_layout_loc (av_receiver f) void* -> has_layout_loc (av_name f) void* ->
    has_layout_loc (av_result f) void* -> has_layout_loc (av_type f) void* ->
    av_receiver f ↦ val_of_loc p -∗ av_name f ↦ val_of_loc q -∗
    av_result f ↦ val_of_loc slot -∗ av_type f ↦ val_of_loc t -∗ attr_scratch f -∗
    slot ↦|void*| -∗ getattro_slot t target -∗
    (getattro_slot t target -∗ attr_invoke e target p q Φ) -∗
    WPs Goto "#22" {{ attr_blocks e f, attr_post f (attr_output slot Φ) }}.
  Proof.
    iIntros (Ha Hb Hc Ht) "Ha Hb Hc Ht Hscratch Hslot Hmethod Hget". attr_jump.
    wps_bind. iApply wp_call_bind.
    iPoseProof (read_getattro _ t target Ht) as "#Hread".
    iApply ("Hread" with "[$Ht $Hmethod]"). iIntros "[Ht Hmethod]". simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hget Hmethod)"). iIntros (v) "H". iDestruct "H" as (x ->) "Hnext".
    set vx := val_of_loc x. wps_bind. subst vx.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (wps_attr_checked e f slot x (Φ x) Hc with "Hc Hslot Hnext") as "Hend".
    iApply (wps_wand with "Hend"). iIntros (ret) "(Hc & Hslot & Hout)".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iFrame "Ha Hb Hc Ht Hscratch". iExists x. by iFrame.
  Qed.

  Theorem wp_PyObject_GetOptionalAttr_custom e (api p q t slot : loc) target Φ :
    attr_custom e target ->
    fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗
    attr_header p q t target -∗ slot ↦|void*| -∗
    (attr_header p q t target -∗ attr_invoke e target p q Φ) -∗
    WP Call (Val api) [Val p; Val q; Val slot] {{ attr_output slot Φ }}.
  Proof.
    iIntros ([Hg [Hc' Hm]]) "Hfn Hchecks Hheader Hslot Hget".
    iApply (wp_attr_frame with "Hfn"). iIntros (f Ha Hb Hc) "Ha Hb Hc Ht Hscratch".
    iApply (wps_attr_route e f p q t _ _ Ha Hb with "Hchecks Hheader Ha Hb Ht").
    iIntros (Ht) "(Hobj & Hname & Hmethod) Ha Hb Ht". rewrite bool_decide_false; last done.
    iApply (wps_attr_custom_route e f _ _ _ Hc' Hm Ht with "Ht Hmethod").
    iIntros "Ht Hmethod". iApply (wps_attr_invoke _ _ _ _ _ _ _ _ Ha Hb Hc Ht
      with "Ha Hb Hc Ht Hscratch Hslot Hmethod").
    iIntros "Hmethod". by iApply ("Hget" with "[$Hobj $Hname $Hmethod]").
  Qed.
End Callback.
