From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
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

  Definition sign_mask_expr a :=
    BinOp AndOp (IntOp u64) (IntOp u64) (tag_expr a)
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 3 i32)).

  Lemma wp_sign_mask a p tag (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ long_tag p tag -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.land tag 3)⌝ -∗ a ↦ val_of_loc p -∗ long_tag p tag -∗ Φ v) -∗
    WP sign_mask_expr a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha Htag HΦ". rewrite /sign_mask_expr.
    iApply wp_left_operand. iApply (wp_read_tag _ _ _ _ Ha with "Ha Htag").
    iIntros (v Hv) "Ha Htag". wp_bind.
    iApply (wp_cast_int _ _ (i2v 3 u64) 3); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ tag 3 (Z.land tag 3)); [done|done|done|done|].
    iIntros (u Hu). iNext.
    iApply ("HΦ" with "[] Ha Htag"). iPureIntro. by eapply val_to_of_Z.
  Qed.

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
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_sign_mask _ _ _ _ Ha with "Ha Htag"). iIntros (u Hu) "Ha Htag".
    iApply (wp_integer_cast _ _ (Z.land tag 3)); [done|done|]. iIntros (m Hm).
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

  (* The numeric cast in CPython's original helpers is defined in
     Caesium when the unsigned subtraction does not underflow. *)
  Lemma wp_numeric_sign a p tag it (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> 0 <= digit_sign tag -> it = i32 \/ it = i64 ->
    a ↦ val_of_loc p -∗ long_tag p tag -∗
    (∀ v, ⌜val_to_Z v it = Some (digit_sign tag)⌝ -∗ a ↦ val_of_loc p -∗ long_tag p tag -∗ Φ v) -∗
    WP (UnOp (CastOp (IntOp it)) (IntOp u64)
        ((UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32))
          -{IntOp u64, IntOp u64} (sign_mask_expr a)))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hpos Hit) "Ha Htag HΦ".
    have Hmask := tag_mask_range tag.
    have Hsign : 0 <= digit_sign tag <= 1 by rewrite /digit_sign in Hpos *; lia.
    iApply wp_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply wp_right_operand.
    iApply (wp_sign_mask _ _ _ _ Ha with "Ha Htag"). iIntros (u Hu) "Ha Htag".
    iApply (wp_int_arithop _ _ _ _ 1 (Z.land tag 3) (digit_sign tag));
      [done|done|done| |].
    { change (0 <= digit_sign tag <= 2^64 - 1). lia. }
    iIntros (r Hr). iNext.
    iApply (wp_integer_cast _ _ (digit_sign tag)); [by eapply val_to_of_Z| |].
    { destruct Hit as [->| ->].
      - change (-(2^31) <= digit_sign tag <= 2^31 - 1). lia.
      - change (-(2^63) <= digit_sign tag <= 2^63 - 1). lia. }
    iIntros (s Hs). by iApply ("HΦ" with "[] Ha Htag").
  Qed.

  Lemma wp_numeric_digit_sign f p tag (Φ : val -> iProp Σ) :
    0 <= digit_sign tag ->
    fntbl_entry f impl__PyLong_NonCompactSign -∗ long_tag p tag -∗
    (∀ v, ⌜val_to_Z v i32 = Some (digit_sign tag)⌝ -∗ long_tag p tag -∗ Φ v) -∗
    WP call_ptr f p {{ Φ }}.
  Proof.
    iIntros (Hpos) "Hfn Htag HΦ". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_numeric_sign _ _ _ _ _ Ha Hpos with "Ha Htag"); first by left.
    iIntros (v Hv) "Ha Htag". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Htag").
  Qed.

  Lemma wps_compact_sign a s p tag d sv blocks (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> digit_ok d -> val_to_Z sv i64 = Some (digit_sign tag) ->
    a ↦ val_of_loc p -∗ s ↦|it_layout i64| -∗ long_tag p tag -∗ digit_cell p 0 d -∗
    (∀ v, ⌜val_to_Z v i64 = Some (digit_sign tag * d)%Z⌝ -∗
      (long_tag p tag ∗ digit_cell p 0 d) -∗ Φ v) -∗
    WPs (Val s <-{IntOp i64} Val sv;
         Return ((use{IntOp i64} (Val s)) ×{IntOp i64, IntOp i64}
           (UnOp (CastOp (IntOp i64)) (IntOp u32) (digit_expr a i32 (i2v 0 i32)))))
    {{ blocks, frame_post (it_layout i64) a s Φ }}.
  Proof.
    iIntros (Ha Hd Hsv) "Ha Hs Htag Hcell HΦ".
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

  Lemma read_compact_value f p tag d :
    digit_ok d -> fntbl_entry f impl_snakeeyes_compact_value -∗
    reads_size (long_tag p tag ∗ digit_cell p 0 d) (call_ptr f p) (digit_sign tag * d).
  Proof.
    iIntros (Hd) "#Hfn !>". iIntros (Φ) "[Htag Hcell] HΦ".
    iApply (wp_one_local_layout (it_layout i64) "op" "sign" with "Hfn"); [done|done|done|].
    iIntros (a s Ha) "Ha Hs". iApply wps_goto; [reflexivity|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_read_sign _ _ _ _ _ _ Ha with "Ha Htag"); [done|by right|].
    iIntros (sv Hsv) "Ha Htag".
    by iApply (wps_compact_sign _ _ _ _ _ _ _ _ Ha Hd Hsv with "Ha Hs Htag Hcell HΦ").
  Qed.

  Lemma read_numeric_compact_value f p tag d :
    0 <= digit_sign tag -> digit_ok d -> fntbl_entry f impl__PyLong_CompactValue -∗
    reads_size (long_tag p tag ∗ digit_cell p 0 d) (call_ptr f p) (digit_sign tag * d).
  Proof.
    iIntros (Hpos Hd) "#Hfn !>". iIntros (Φ) "[Htag Hcell] HΦ".
    iApply (wp_one_local_layout (it_layout i64) "op" "sign" with "Hfn"); [done|done|done|].
    iIntros (a s Ha) "Ha Hs". iApply wps_goto; [reflexivity|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_numeric_sign _ _ _ _ _ Ha Hpos with "Ha Htag"); first by right.
    iIntros (sv Hsv) "Ha Htag".
    by iApply (wps_compact_sign _ _ _ _ _ _ _ _ Ha Hd Hsv with "Ha Hs Htag Hcell HΦ").
  Qed.
End Helpers.
