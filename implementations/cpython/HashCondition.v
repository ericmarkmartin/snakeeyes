From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Exception Stack.
From SnakeEyes.CPython Require Import HashFailure TruthOps GCScheduling.

Local Open Scope string_scope.

Definition equals_sentinel (h : loc) :=
  BinOp (EqOp i32) (IntOp ssize_t) (IntOp ssize_t)
    (use{IntOp ssize_t} (Val h))%E hash_sentinel.

Definition hash_overflow (h probe : loc) :=
  LogicalAnd (IntOp i32) (IntOp i32) i32 (equals_sentinel h)
    (nonnull (Call (Val probe) [])).

Section Condition.
  Context `{!refinedcG Σ}.

  Lemma wp_equals_sentinel h v n (Φ : val -> iProp Σ) :
    has_layout_loc h (it_layout ssize_t) -> val_to_Z v ssize_t = Some n ->
    h ↦ v -∗
    (h ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (n = -1))) i32)) -∗
    WP equals_sentinel h {{ Φ }}.
  Proof.
    iIntros (Hh Hv) "Hh Hnext". rewrite /equals_sentinel. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hh Hv with "Hh"). iIntros "Hh".
    iApply wp_right_operand. iApply wp_hash_sentinel.
    iApply (wp_int_eq _ _ _ n (-1)); [done|done|]. iNext. by iApply "Hnext".
  Qed.

  Lemma wp_pointer_value_ne v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some p -> wp_if_precond p -∗
    Φ (i2v (bool_to_Z (bool_decide (p ≠ NULL_loc))) i32) -∗
    WP nonnull (Val v) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hp HΦ". rewrite /nonnull.
    iApply (wp_binop_det (i2v (bool_to_Z (bool_decide (p ≠ NULL_loc))) i32)).
    iIntros (σ) "Hσ".
    iDestruct (wp_if_precond_heap_loc_eq with "Hp Hσ") as %Heq.
    iApply fupd_mask_intro; first done. iIntros "HE".
    iSplit; last first. { iNext. iMod "HE". by iFrame. }
    iPureIntro. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc (val_of_loc NULL_loc) = _).
      rewrite val_to_of_loc. intros [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite Heq. intros [= <-].
      revert select (val_of_Z _ _ _ = _).
      rewrite val_of_Z_bool negb_bool_decide_eq. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [exact Hv|apply val_to_of_loc|exact Heq| |apply val_of_Z_bool].
      by rewrite negb_bool_decide_eq.
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable class : W -> E -> loc.

  Definition indicator_safe : iProp Σ :=
    (□ ∀ w e, runtime w (Some e) -∗ wp_if_precond (class w e) ∗ runtime w (Some e))%I.

  Lemma wp_indicator_ne probe w err (Φ : val -> iProp Σ) :
    occurred_spec runtime class probe -∗ indicator_safe -∗ runtime w err -∗
    (runtime w err -∗ Φ (i2v (bool_to_Z (if err is Some _ then true else false)) i32)) -∗
    WP nonnull (Call (Val probe) []) {{ Φ }}.
  Proof.
    iIntros "#Hprobe #Hsafe Hw Hnext". iApply wp_left_operand.
    iApply (wp_wand with "(Hprobe Hw)"). iIntros (v) "[%Hv Hw]".
    destruct err as [e|].
    - destruct Hv as [Hv Hnz]. iDestruct ("Hsafe" with "Hw") as "[Hvalid Hw]".
      iApply (wp_pointer_value_ne _ _ _ Hv with "Hvalid").
      rewrite bool_decide_true; first by iApply "Hnext".
      intros Heq. rewrite Heq in Hnz. done.
    - iApply (wp_pointer_value_ne _ _ _ Hv with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_false; first by iApply "Hnext". by intros H; apply H.
  Qed.

  (* Only an actual -1 causes PyErr_Occurred to run. A successful -1
     result still takes the non-overflow branch. *)
  Lemma wp_hash_overflow probe h v n w err (Φ : val -> iProp Σ) :
    has_layout_loc h (it_layout ssize_t) -> val_to_Z v ssize_t = Some n ->
    (err ≠ None -> n = -1) ->
    occurred_spec runtime class probe -∗ indicator_safe -∗ runtime w err -∗ h ↦ v -∗
    (runtime w err -∗ h ↦ v -∗
      Φ (i2v (bool_to_Z (if err is Some _ then true else false)) i32)) -∗
    WP hash_overflow h probe {{ Φ }}.
  Proof.
    iIntros (Hh Hv Herror) "#Hprobe #Hsafe Hw Hh Hnext". rewrite /hash_overflow.
    rewrite /LogicalAnd. wp_bind.
    iApply (wp_equals_sentinel _ _ _ _ Hh Hv with "Hh"). iIntros "Hh".
    destruct (bool_decide (n = -1)) eqn:Hminus.
    - iApply (wp_if_int _ _ _ _ _ 1); first done. wp_bind.
      iApply (wp_indicator_ne with "Hprobe Hsafe Hw"). iIntros "Hw".
      destruct err; [iApply (wp_if_int _ _ _ _ _ 1)|iApply (wp_if_int _ _ _ _ _ 0)];
        try done; iApply @wp_value; by iApply ("Hnext" with "Hw Hh").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      have -> : err = None.
      { destruct err; last done. apply bool_decide_eq_false_1 in Hminus.
        exfalso. apply Hminus. by apply Herror. }
      by iApply ("Hnext" with "Hw Hh").
  Qed.
End Condition.
