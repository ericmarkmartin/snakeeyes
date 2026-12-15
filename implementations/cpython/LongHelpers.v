From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Probe Payload LongCode LongValue LongFields.

Local Open Scope string_scope.

Section Helpers.
  Context `{!refinedcG Σ}.

  Lemma read_PyLong_IsCompact f p tag :
    fntbl_entry f impl__PyLong_IsCompact -∗
    reads_flag (long_tag p tag) (call_ptr f p) (bool_decide (tag < 16)).
  Proof.
    iIntros "#Hfn !>" (Φ) "Htag HΦ". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_left_operand.
    iApply (wp_read_tag _ _ _ _ Ha with "Ha Htag"). iIntros (v Hv) "Ha Htag".
    wp_bind. iApply (wp_int_arithop _ _ _ _ 2 3 16); [done|done|done|done|].
    iIntros (u Hu). iNext. wp_bind.
    iApply (wp_integer_cast _ _ 16); [by eapply val_to_of_Z|done|]. iIntros (r Hr).
    iApply (wp_order _ _ _ tag 16 false); [done|done|]. iNext. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iApply ("HΦ" with "[] Htag"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_PyLong_DigitCount f p tag :
    fntbl_entry f impl__PyLong_DigitCount -∗
    reads_size (long_tag p tag) (call_ptr f p) (digit_count tag).
  Proof.
    iIntros "#Hfn !>" (Φ) "Htag HΦ". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_operand. iApply wp_left_operand.
    iApply (wp_read_tag _ _ _ _ Ha with "Ha Htag"). iIntros (v Hv) "Ha Htag".
    have Hrange := val_to_Z_in_range _ _ _ Hv.
    wp_bind. iApply (wp_cast_int _ _ (i2v 3 u64) 3); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ tag 3 (digit_count tag)); [done|done|done| |].
    { split; first done. exact (proj1 Hrange). }
    iIntros (u Hu). iNext.
    iApply (wp_integer_cast _ _ (digit_count tag)); [by eapply val_to_of_Z|by apply digit_count_range|].
    iIntros (r Hr). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Htag").
  Qed.

  Lemma wp_right_operand op ot ot' (lhs : val) (rhs : expr) (Φ : val -> iProp Σ) :
    WP rhs {{ v, WP BinOp op ot ot' (Val lhs) (Val v) {{ Φ }} }} -∗
    WP BinOp op ot ot' (Val lhs) rhs {{ Φ }}.
  Proof. iIntros "Hrhs". wp_bind. done. Qed.

  Definition sign_mask_expr a :=
    BinOp AndOp (IntOp u64) (IntOp u64) (tag_expr a)
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 3 i32)).

  Lemma wp_read_sign a p tag one it (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> val_to_Z one it = Some 1 -> it = i32 \/ it = i64 ->
    a ↦ val_of_loc p -∗ long_tag p tag -∗
    (∀ v, ⌜val_to_Z v it = Some (digit_sign tag)⌝ -∗ a ↦ val_of_loc p -∗ long_tag p tag -∗ Φ v) -∗
    WP BinOp SubOp (IntOp it) (IntOp it) (Val one)
      (UnOp (CastOp (IntOp it)) (IntOp u64) (sign_mask_expr a)) {{ Φ }}.
  Proof.
    iIntros (Ha Hone Hit) "Ha Htag HΦ".
    have Hmask := tag_mask_range tag.
    have Hfit : Z.land tag 3 ∈ it.
    { destruct Hit as [->| ->].
      - change (-(2^31) <= Z.land tag 3 <= 2^31 - 1). lia.
      - change (-(2^63) <= Z.land tag 3 <= 2^63 - 1). lia. }
    have Hsign : digit_sign tag ∈ it.
    { destruct Hit as [->| ->].
      - change (-(2^31) <= 1 - Z.land tag 3 <= 2^31 - 1). lia.
      - change (-(2^63) <= 1 - Z.land tag 3 <= 2^63 - 1). lia. }
    iApply wp_right_operand. iApply wp_operand. rewrite /sign_mask_expr.
    iApply wp_left_operand. iApply (wp_read_tag _ _ _ _ Ha with "Ha Htag").
    iIntros (v Hv) "Ha Htag". wp_bind.
    iApply (wp_cast_int _ _ (i2v 3 u64) 3); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ tag 3 (Z.land tag 3)); [done|done|done|done|].
    iIntros (u Hu). iNext.
    iApply (wp_integer_cast _ _ (Z.land tag 3)); [by eapply val_to_of_Z|done|]. iIntros (m Hm).
    iApply (wp_int_arithop _ _ _ _ 1 (Z.land tag 3) (digit_sign tag)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("HΦ" with "[] Ha Htag"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_digit_sign f p tag (Φ : val -> iProp Σ) :
    fntbl_entry f impl_snakeeyes_digit_sign -∗ long_tag p tag -∗
    (∀ v, ⌜val_to_Z v i32 = Some (digit_sign tag)⌝ -∗ long_tag p tag -∗ Φ v) -∗
    WP call_ptr f p {{ Φ }}.
  Proof.
    iIntros "Hfn Htag HΦ". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_read_sign _ _ _ _ _ _ Ha with "Ha Htag"); [done|by left|].
    iIntros (v Hv) "Ha Htag". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Htag").
  Qed.

  Lemma read_compact_value f p tag d :
    digit_ok d -> fntbl_entry f impl_snakeeyes_compact_value -∗
    reads_size (long_tag p tag ∗ digit_cell p 0 d) (call_ptr f p) (digit_sign tag * d).
  Proof.
    iIntros (Hd) "#Hfn !>". iIntros (Φ) "[Htag Hcell] HΦ".
    iApply (wp_call (val_of_loc f) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|s [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hs _]".
      iExists (λ v, (a ↦|void*| ∗ s ↦|it_layout i64| ∗ Φ v)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hs & HΦ)". by iFrame. }
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
      iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      iApply (wp_read_sign _ _ _ _ _ _ Ha with "Ha Htag"); [done|by right|].
      iIntros (sv Hsv) "Ha Htag".
      iApply (wps_store _ _ _ (IntOp i64) with "Hs"); first exact (val_to_Z_length _ _ _ Hsv).
      iIntros (Hs) "Hs". wps_bind. iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs".
      iApply wp_right_operand. iApply wp_operand.
      iApply (wp_read_digit _ _ _ _ 0 _ _ Ha with "Ha Hcell"); first done.
      iIntros (v Hv) "Ha Hcell". iApply (wp_integer_cast _ _ d); [done| |].
      { change (-(2^63) <= d <= 2^63 - 1). rewrite /digit_ok in Hd. lia. }
      iIntros (u Hu).
      iApply (wp_int_arithop _ _ _ _ (digit_sign tag) d (digit_sign tag * d));
        [done|done|done|by apply compact_range|].
      iIntros (r Hr). iNext. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hs"; first by iApply (forget_int _ _ _ _ Hs Hsv with "Hs").
      iApply ("HΦ" with "[] [$Htag $Hcell]"). iPureIntro. by eapply val_to_of_Z.
  Qed.
End Helpers.
