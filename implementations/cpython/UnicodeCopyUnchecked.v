From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeCopyFrame UnicodeCopyRegisters UnicodeCopyBytes.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition cc_need (a : loc) left right :=
  LogicalAnd (IntOp u32) (IntOp u32) i32
    (UnOp (CastOp (IntOp u32)) (IntOp i32)
      (LogicalAnd (IntOp i32) (IntOp i32) i32 (use{IntOp i32} (Val a))%E left)) right.

Section Unchecked.
  Context `{!refinedcG Σ}.

  (* The two short-circuit operations use different integer types.
     With check_maxchar = 0 neither ASCII test nor the maximum scan
     is reached. *)
  Lemma wp_cc_unchecked a left right (Φ : val -> iProp Σ) :
    integer_field a i32 0 -∗ (integer_field a i32 0 -∗ Φ (i2v 0 i32)) -∗
    WP cc_need a left right {{ Φ }}.
  Proof.
    iIntros "Ha Hnext". rewrite /cc_need.
    set guard := UnOp (CastOp (IntOp u32)) (IntOp i32)
      (LogicalAnd (IntOp i32) (IntOp i32) i32 (use{IntOp i32} (Val a))%E left).
    rewrite /LogicalAnd. wp_bind. subst guard. iApply wp_operand.
    rewrite /LogicalAnd. wp_bind.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply (wp_if_int _ _ _ _ _ 0); first exact Hv. iApply @wp_value.
    iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. by iApply "Hnext".
  Qed.

  Lemma wps_cc_direct e s dst i src j n width x y (R : iProp Σ) :
    cc_saved s dst i src j n width x y -∗
    (cc_registers s -∗ cc_temps e s) -∗
    cc_span e x i y j width n R -∗
    WPs Goto "#3" {{ cc_blocks e s, cc_post e s (λ _, R) }}.
  Proof.
    iIntros "((Hd & Hi & Hs & Hj & Hn & Hflag) & Hfrom & Hto) Hback Hspan".
    cc_jump. wps_bind. iApply (wp_cc_unchecked with "Hflag"). iIntros "Hflag".
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. cc_jump. cc_jump. wps_bind.
    iPoseProof (wp_cc_memcpy e s dst i src j n width x y R
      with "[$Hd $Hi $Hs $Hj $Hn $Hflag $Hfrom $Hto] Hspan") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hsaved HR]".
    iDestruct (cc_saved_close with "Hsaved") as "[Hclosed Hregs]".
    iSpecialize ("Hback" with "Hregs").
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    cc_jump. iApply wps_return. by iFrame.
  Qed.
End Unchecked.
