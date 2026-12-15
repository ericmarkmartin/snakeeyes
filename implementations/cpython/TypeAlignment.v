From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Stack Branch TypeInfo.
From SnakeEyes.CPython Require Import TruthOps TypeDataCode.

Local Open Scope Z_scope.

(* CPython evaluates size + 16 before subtracting one. *)
Definition alignable x := 0 ≤ x ∧ x + 16 ≤ max_int i64.

Lemma aligned_extension x :
  Z.land (x + 16 - 1) (-16) = padded type_alignment x.
Proof.
  change (Z.land (x+16-1) (Z.lnot (Z.ones 4)) = (x+15)/16*16).
  rewrite -Z.sub_land_same_l Z.land_ones; last done.
  change (x + 16 - 1 - (x + 16 - 1) mod 16 = (x+15)/16*16).
  replace (x + 16 - 1) with (x + 15) by lia.
  pose proof (Z.div_mod (x+15) 16 ltac:(lia)). lia.
Qed.

Definition type_mask :=
  UnOp (CastOp (IntOp i64)) (IntOp i32)
    (UnOp NotIntOp (IntOp i32)
      (BinOp SubOp (IntOp i32) (IntOp i32) (Val (i2v 16 i32)) (Val (i2v 1 i32)))).

Section Alignment.
  Context `{!refinedcG Σ}.

  Lemma wp_signed_complement v n bits (Φ : val -> iProp Σ) :
    val_to_Z v i32 = Some n -> val_of_Z (Z.lnot n) i32 None = Some bits ->
    ▷ Φ bits -∗ WP UnOp NotIntOp (IntOp i32) (Val v) {{ Φ }}.
  Proof.
    iIntros (Hv Hmask) "HΦ". iApply (wp_unop_det_pure bits); last done.
    intros σ r. split.
    - inversion 1; simplify_eq. rewrite (_ : it_signed i32 = true) in H2; last done.
      by rewrite Hmask in H2; congruence.
    - intros ->. eapply NotIntOpI; [exact Hv|exact Hmask].
  Qed.

  Lemma wp_type_mask (Φ : val -> iProp Σ) :
    (∀ v, ⌜val_to_Z v i64 = Some (-16)⌝ -∗ Φ v) -∗ WP type_mask {{ Φ }}.
  Proof.
    iIntros "Hnext". rewrite /type_mask. iApply wp_operand. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 16 1 15); [done|done|done|done|].
    iIntros (v Hv). iNext.
    iApply (wp_signed_complement _ 15 (i2v (-16) i32)); [by eapply val_to_of_Z|done|].
    iNext. iApply (wp_integer_cast _ _ (-16)); [done|done|].
    iIntros (u Hu). by iApply "Hnext".
  Qed.

  Lemma wp_align_up api v x :
    val_to_Z v i64 = Some x -> alignable x ->
    fntbl_entry api impl__align_up -∗
    WP Call (Val api) [Val v] {{ r, ⌜val_to_Z r i64 = Some (padded type_alignment x)⌝ }}.
  Proof.
    iIntros (Hv [Hpos Hmax]) "Hfn".
    have Hsum : x + 16 ∈ i64.
    { change (x+16 ≤ 2^63-1) in Hmax. change (-2^63 ≤ x+16 ≤ 2^63-1). lia. }
    have Hsub : x + 16 - 1 ∈ i64.
    { change (x+16 ≤ 2^63-1) in Hmax. change (-2^63 ≤ x+16-1 ≤ 2^63-1). lia. }
    iApply (wp_call (val_of_loc api) [v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ r, (a ↦|it_layout i64| ∗ ⌜val_to_Z r i64 = Some (padded type_alignment x)⌝)%I).
      iSplitL; last by iIntros (r) "[Ha Hr]"; iFrame.
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_left_operand. iApply wp_left_operand. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply wp_right_operand. iApply (wp_integer_cast _ _ 16); [done|done|].
      iIntros (a16 H16).
      iApply (wp_int_arithop _ _ _ _ x 16 (x+16)); [done|done|done|done|].
      iIntros (sum Hs). iNext.
      iApply wp_right_operand. iApply (wp_integer_cast _ _ 1); [done|done|].
      iIntros (one H1).
      iApply (wp_int_arithop _ _ _ _ (x+16) 1 (x+16-1)); [by eapply val_to_of_Z|done|done|done|].
      iIntros (diff Hd). iNext. iApply wp_right_operand. iApply wp_type_mask.
      iIntros (mask Hmask).
      iApply (wp_int_arithop _ _ _ _ (x+16-1) (-16) (Z.land (x+16-1) (-16)));
        [by eapply val_to_of_Z|done|done|done|].
      iIntros (r Hr). iNext. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". iFrame "Ha".
      iPureIntro. rewrite -aligned_extension. by eapply val_to_of_Z.
  Qed.
End Alignment.
