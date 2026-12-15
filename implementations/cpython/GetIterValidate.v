From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol Iteration.
From SnakeEyes.CAPI Require Import Stack Branch Protocol.
From SnakeEyes.CPython Require Import TruthOps ReferenceWrappers HashCondition
  GetIterFrame GetIterBranches.

Local Open Scope string_scope.

Section Validate.
  Context `{!refinedcG Σ}.

  Definition gi_idle f : iProp Σ :=
    (gi_obj f ↦|void*| ∗ gi_slot f ↦|void*| ∗ gi_t f ↦|void*|)%I.

  Lemma wps_gi_return e k f v r Φ :
    has_layout_loc (gi_res f) void* -> val_to_loc v = Some r ->
    gi_idle f -∗ gi_temporaries f -∗ gi_res f ↦ v -∗ Φ v -∗
    WPs Goto (gi_label k "#6" "#2") {{gi_blocks e k f, gi_post f Φ}}.
  Proof.
    iIntros (Hr Hv) "(Ha & Hslot & Ht) Htmp Hr HΦ".
    iApply (wps_goto _ _ _ (Return (use{PtrOp} (Val (gi_res f))))%E); first by destruct k.
    iNext. wps_bind.
    iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iPoseProof (forget_reference _ _ _ Hr Hv with "Hr") as "Hr".
    iApply wps_return. by iFrame.
  Qed.

  (* A failed slot result must bypass the validation call and propagate
     its own exception. Either encoding of NULL survives the local. *)
  Lemma wps_gi_failed e k f v Φ :
    has_layout_loc (gi_res f) void* -> val_to_loc v = Some NULL_loc ->
    gi_idle f -∗ gi_temporaries f -∗ gi_res f ↦ v -∗ Φ v -∗
    WPs gi_validate e k f {{gi_blocks e k f, gi_post f Φ}}.
  Proof.
    iIntros (Hr Hv) "Hidle Htmp Hr HΦ".
    rewrite /gi_validate /gi_guard /LogicalAnd /nonnull.
    wps_bind. wp_bind.
    iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr". wp_bind.
    iApply (wp_pointer_value_ne _ _ _ Hv with "[]"); first iApply wp_if_precond_null.
    rewrite bool_decide_false; last by intros H; apply H.
    iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Goto (gi_label k "#6" "#2"))); first by destruct k.
    iNext. by iApply (wps_gi_return _ _ _ _ _ _ Hr Hv with "Hidle Htmp Hr HΦ").
  Qed.

  Context {W O E : Type}.
  Variable caps : W -> O -> capability -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Lemma wp_gi_guard e k f r x w (Φ : val -> iProp Σ) :
    has_layout_loc (gi_res f) void* -> r <> NULL_loc ->
    check_spec caps runtime owned (iter_check k) (gi_check e) -∗ loc_in_bounds r 0 -∗
    owned r x -∗ runtime w None -∗ gi_res f ↦ val_of_loc r -∗
    (owned r x -∗ runtime w None -∗ gi_res f ↦ val_of_loc r -∗
      Φ (i2v (if supports (iter_check k) (caps w x) then 0 else 1) i32)) -∗
    WP gi_guard e f {{Φ}}.
  Proof.
    iIntros (Hr Hnz) "#Hcheck #Hbounds Hx Hw Hr Hnext".
    rewrite /gi_guard /LogicalAnd /nonnull. wp_bind.
    iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr". wp_bind.
    iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
    rewrite bool_decide_true; last done. iApply (wp_if_int _ _ _ _ _ 1); first done.
    wp_bind. iApply wp_right_operand. iApply (wp_call_pointer _ _ _ _ Hr with "Hr"). iIntros "Hr".
    iApply (wp_wand with "(Hcheck Hx Hw)"). iIntros (v) "(%Hv & Hx & Hw)".
    iApply (wp_int_eq (i2v 0 i32) _ i32 0 _ _ ltac:(done) Hv). iNext.
    destruct (supports (iter_check k) (caps w x)).
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      by iApply ("Hnext" with "Hx Hw Hr").
    - iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      by iApply ("Hnext" with "Hx Hw Hr").
  Qed.
End Validate.
