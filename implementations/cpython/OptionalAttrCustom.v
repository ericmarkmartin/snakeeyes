From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack IntBranch Branch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers OptionalAttrCode OptionalAttrFrame
  OptionalAttrSlot OptionalAttrRoute.

Local Open Scope string_scope.

Definition attr_custom e target :=
  target ≠ oa_generic e ∧ target ≠ oa_class e ∧ target ≠ oa_module e.

Section Custom.
  Context `{!refinedcG Σ}.

  (* CPython compares two other distinguished implementations before
     it takes the ordinary indirect tp_getattro call. Since the slot
     has function provenance the legacy tp_getattr path is unreachable. *)
  Lemma wps_attr_custom_route e f t target Φ :
    target ≠ oa_class e -> target ≠ oa_module e ->
    has_layout_loc (av_type f) void* ->
    av_type f ↦ val_of_loc t -∗ getattro_slot t target -∗
    (av_type f ↦ val_of_loc t -∗ getattro_slot t target -∗
       WPs Goto "#22" {{ attr_blocks e f, Φ }}) -∗
    WPs Goto "#36" {{ attr_blocks e f, Φ }}.
  Proof.
    iIntros (Hct Hmd Ht) "Ht Hslot Hnext".
    attr_jump. attr_jump. wps_bind.
    iPoseProof (test_getattro _ t target (oa_class e) Ht) as "#Hclass".
    iApply ("Hclass" with "[$Ht $Hslot]"). iIntros (v Hv) "[Ht Hslot]".
    rewrite bool_decide_false in Hv; last done.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    attr_jump. wps_bind. iApply wp_left_operand.
    iPoseProof (read_getattro _ t target Ht) as "#Hread".
    iApply ("Hread" with "[$Ht $Hslot]"). iIntros "[Ht Hslot]".
    iApply wp_right_operand. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iAssert (reads_ptr True (Val (fn_loc target)) (fn_loc target)) as "#Hvalue".
    { iIntros "!>" (Ψ) "_ Hret". iApply @wp_value. by iApply "Hret". }
    iPoseProof (same_function _ _ _ (oa_module e) with "Hvalue") as "#Hmodule".
    iApply ("Hmodule" with "[//]"). iIntros (u Hu) "_".
    rewrite bool_decide_false in Hu; last done.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    attr_jump. wps_bind. iApply wp_left_operand.
    iApply ("Hread" with "[$Ht $Hslot]"). iIntros "[Ht Hslot]".
    iApply (wp_reference_test _ _ _ (val_to_of_loc (fn_loc target)) with "[]").
    { by rewrite /wp_if_precond /fn_loc. }
    rewrite (bool_decide_true (fn_loc target ≠ NULL_loc)); last by discriminate.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ht Hslot").
  Qed.
End Custom.
