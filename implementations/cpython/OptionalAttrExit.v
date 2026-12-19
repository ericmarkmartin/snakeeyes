From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack IntBranch Branch.
From SnakeEyes.CPython Require Import ReferenceWrappers OptionalAttrCode OptionalAttrFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition attr_null_status (err : loc) :=
  if bool_decide (err ≠ NULL_loc) then i2v (-1) i32 else i2v 0 i32.

Section Exit.
  Context `{!refinedcG Σ}.

  Definition attr_indicator e (Φ : val -> iProp Σ) :=
    (WP Call (Val (oa_occurred e)) [] {{ v, ∃ err,
      ⌜val_to_loc v = Some err⌝ ∗ wp_if_precond err ∗ Φ (attr_null_status err) }})%I.

  (* Only the null result path reads the pending exception type. *)
  Lemma wps_attr_missing e f Φ :
    attr_indicator e Φ -∗ WPs Goto "#30" {{ attr_blocks e f, Φ }}.
  Proof.
    iIntros "Hread". attr_jump. wps_bind.
    iApply (wp_wand with "Hread"). iIntros (v) "H".
    iDestruct "H" as (err Hv) "[Htest Hnext]".
    iApply (wps_if_ptr _ _ _ _ _ _ _ Hv with "Htest").
    rewrite /attr_null_status. destruct (bool_decide (err ≠ NULL_loc)).
    - attr_jump. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. by iApply wps_return.
    - attr_jump. attr_jump. by iApply wps_return.
  Qed.

  Definition attr_outcome e x (Φ : val -> iProp Σ) :=
    (wp_if_precond x ∗
      if decide (x = NULL_loc) then attr_indicator e Φ else Φ (i2v 1 i32))%I.

  (* Store and re-read *result before testing the indicator. The
     caller obtains the exact stored pointer, including on failure. *)
  Lemma wps_attr_output e f slot x Φ :
    has_layout_loc (av_result f) void* ->
    av_result f ↦ val_of_loc slot -∗ slot ↦|void*| -∗ attr_outcome e x Φ -∗
    WPs (Val slot <-{PtrOp} Val x;
      if{IntOp i32, Some "#30"}:
        (use{PtrOp} (!{PtrOp} (Val (av_result f)))) !={PtrOp, PtrOp, i32} NULL
        then Goto "#34" else Goto "#35")
      {{ attr_blocks e f, λ v, av_result f ↦|void*| ∗ slot ↦ val_of_loc x ∗ Φ v }}.
  Proof.
    iIntros (Hc) "Hc Hslot [Htest Hnext]".
    iApply (wps_store _ _ _ PtrOp with "Hslot"); first apply val_of_loc_n_length.
    iIntros (Hslot) "Hslot". wps_bind. iApply wp_left_operand. wp_bind.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_reference_test _ _ _ (val_to_of_loc x) with "Htest").
    destruct (decide (x = NULL_loc)) as [->|Hnz].
    - rewrite bool_decide_false; last naive_solver.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. attr_jump.
      iPoseProof (wps_attr_missing e f Φ with "Hnext") as "Hret".
      iApply (wps_wand with "Hret").
      by iIntros (v) "HΦ"; iFrame.
    - rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. attr_jump. iApply wps_return.
      by iFrame.
  Qed.
End Exit.
