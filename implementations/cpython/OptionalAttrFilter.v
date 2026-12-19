From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack IntBranch Branch.
From SnakeEyes.CPython Require Import OptionalAttrCode OptionalAttrFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Filter.
  Context `{!refinedcG Σ}.

  (* Read the global only on the null result path, after the callback.
     The reader's loan ends before running the exception matcher. *)
  Definition attr_filter e (Φ : val -> iProp Σ) : iProp Σ :=
    (⌜has_layout_loc (oa_attr_error e) void*⌝ ∗
     ∃ a r, oa_attr_error e ↦{r} val_of_loc a ∗
       (oa_attr_error e ↦{r} val_of_loc a -∗
        WP call_ptr (oa_matches e) a {{ v, ∃ n,
          ⌜val_to_Z v i32 = Some n⌝ ∗
          if decide (n = 0) then Φ (i2v (-1) i32) else
            WP Call (Val (oa_clear e)) [] {{ _, Φ (i2v 0 i32) }} }}))%I.

  Lemma wps_attr_filter e f Φ :
    attr_filter e Φ -∗ WPs Goto "#4" {{ attr_blocks e f, Φ }}.
  Proof.
    iIntros "[%Hl Hfilter]". iDestruct "Hfilter" as (a r) "[Hcell Htest]".
    attr_jump. wps_bind. iApply wp_right_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iApply (wp_wand with "(Htest Hcell)"). iIntros (v) "H".
    iDestruct "H" as (n Hv) "Hnext".
    iApply (wp_int_eq _ _ _ 0 n); [done|done|]. iNext.
    destruct (decide (n = 0)) as [->|Hnz].
    - rewrite (bool_decide_true (0 = 0)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      attr_jump. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. by iApply wps_return.
    - rewrite (bool_decide_false (0 = n)); last congruence.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      attr_jump. attr_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (ret) "Hnext".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply wps_return.
  Qed.
End Filter.
