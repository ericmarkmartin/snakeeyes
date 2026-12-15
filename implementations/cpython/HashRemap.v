From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import HashInteger.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import HashCondition HashSlotFrame ReferenceTemps.

Local Open Scope string_scope.

Section Remap.
  Context `{!refinedcG Σ}.

  Definition hash_cleanup dec r n (Φ : val -> iProp Σ) :=
    (WP call_ptr dec r {{ _, ∀ v, ⌜val_to_Z v ssize_t = Some n⌝ -∗ Φ v }})%I.

  Lemma wps_finish_hash env f r v n Φ :
    has_layout_loc (hs_result f) void* -> has_layout_loc (hs_value f) (it_layout ssize_t) ->
    val_to_Z v ssize_t = Some n ->
    slot_idle f -∗ hs_result f ↦ val_of_loc r -∗ hs_value f ↦ v -∗
    hash_cleanup (hs_decref env) r n Φ -∗
    WPs Goto "#6" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hr Hh Hv) "Hidle Hr Hh Hdrop". hash_slot_jump.
    iApply (wps_release_local _ _ _ _ _ _ _ Hr with "Hr Hdrop"). iIntros "Hr Hnext".
    wps_bind. iApply (wp_int_local _ _ _ _ _ Hh Hv with "Hh"). iIntros "Hh".
    iApply wps_return. iPoseProof (forget_int _ _ _ _ Hh Hv with "Hh") as "Hh".
    iFrame "Hidle Hr Hh". by iApply "Hnext".
  Qed.

  Lemma wps_remap_hash env f r v n Φ :
    has_layout_loc (hs_result f) void* -> has_layout_loc (hs_value f) (it_layout ssize_t) ->
    val_to_Z v ssize_t = Some n ->
    slot_idle f -∗ hs_result f ↦ val_of_loc r -∗ hs_value f ↦ v -∗
    hash_cleanup (hs_decref env) r (reserve_error n) Φ -∗
    WPs Goto "#5" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hr Hh Hv) "Hidle Hr Hh Hdrop". hash_slot_jump. wps_bind.
    iApply (wp_equals_sentinel _ _ _ _ Hh Hv with "Hh"). iIntros "Hh".
    destruct (Z.eq_dec n (-1)) as [->|Hother].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      hash_slot_jump. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-2) i32) 2); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-2) ssize_t) (-2)); [done|done|]. iNext.
      iPoseProof (forget_int _ _ _ _ Hh Hv with "Hh") as "Hh".
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Hh"); first done. iIntros (_) "Hh".
      by iApply (wps_finish_hash _ _ _ _ (-2) with "Hidle Hr Hh Hdrop").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      hash_slot_jump. rewrite /reserve_error (proj2 (Z.eqb_neq _ _) Hother).
      by iApply (wps_finish_hash with "Hidle Hr Hh Hdrop").
  Qed.
End Remap.
