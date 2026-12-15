From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps LongValue LongWord LongFrame.

Local Open Scope string_scope.

Section Finish.
  Context `{!refinedcG Σ}.

  Definition long_last frame sv xv : iProp Σ :=
    (long_arg frame ↦|void*| ∗ digit_index frame ↦|it_layout i64| ∗
     previous_word frame ↦|it_layout u64| ∗ long_local frame ↦|void*| ∗
     current_sign frame ↦ sv ∗ current_word frame ↦ xv)%I.

  Lemma long_last_stack frame sv xv s x :
    long_frame_layout frame -> val_to_Z sv i32 = Some s -> val_to_Z xv u64 = Some x ->
    long_last frame sv xv -∗ long_stack frame.
  Proof.
    iIntros ((_ & _ & _ & Hx & _ & Hs) Hsv Hxv) "(Ha & Hi & Hp & Hv & Hs & Hx)".
    iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
    iPoseProof (forget_int _ _ _ _ Hx Hxv with "Hx") as "Hx". by iFrame.
  Qed.

  Lemma wps_small_long env frame sv xv s x Φ :
    long_frame_layout frame -> val_to_Z sv i32 = Some s -> val_to_Z xv u64 = Some x ->
    nonzero_sign s -> x <= max_int i64 ->
    long_last frame sv xv -∗ long_exit env frame (x * s) Φ -∗
    WPs Goto "#8" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    iIntros (Hl Hsv Hxv Hs Hsmall) "(Ha & Hi & Hp & Hv & Hs & Hx) Hexit".
    have Hrange := val_to_Z_in_range _ _ _ Hxv.
    have Hx : x ∈ i64 by split; [exact (Z.le_trans (min_int i64) 0 x ltac:(done) (proj1 Hrange))|done].
    have Hsign : s ∈ i64 by destruct Hs as [->| ->].
    pose proof Hl as (Ha & Hi & Hp & Hword & Hv & Hsignloc).
    long_jump. wps_bind. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hword Hxv with "Hx"). iIntros "Hx".
    iApply (wp_integer_cast _ _ x); [done|done|]. iIntros (u Hu).
    wp_bind. iApply (wp_int_local _ _ _ _ _ Hsignloc Hsv with "Hs"). iIntros "Hs".
    wp_bind. iApply (wp_integer_cast _ _ s); [done|done|]. iIntros (z Hz).
    iApply (wp_int_arithop _ _ _ _ x s (x * s)); [done|done|done| |].
    { exact (small_signed_word _ _ Hs Hrange Hsmall). }
    iIntros (r Hr). iNext. iApply wps_return. iApply (long_success with "[Ha Hi Hp Hv Hs Hx] Hexit").
    - by eapply val_to_of_Z.
    - by iApply (long_last_stack _ _ _ _ _ Hl Hsv Hxv with "[$Ha $Hi $Hp $Hv $Hs $Hx]").
  Qed.

  Lemma wps_return_min env frame Φ :
    long_stack frame -∗ long_exit env frame (min_int i64) Φ -∗
    WPs Goto "#10" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    iIntros "Hstack Hexit". long_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_neg_int _ _ (i2v (-9223372036854775807) i64) 9223372036854775807); [done|done|].
    iNext. wp_bind. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (-9223372036854775807) 1 (min_int i64)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply wps_return.
    iApply (long_success with "Hstack Hexit"). by eapply val_to_of_Z.
  Qed.

  Lemma wps_large_long env frame sv xv s x Φ :
    long_frame_layout frame -> val_to_Z sv i32 = Some s -> val_to_Z xv u64 = Some x ->
    nonzero_sign s -> ~ (x <= max_int i64) ->
    long_last frame sv xv -∗ long_exit env frame (x * s) Φ -∗
    WPs Goto "#9" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    iIntros (Hl Hsv Hxv Hs Hlarge) "(Ha & Hi & Hp & Hv & Hs & Hx) Hexit".
    pose proof Hl as (_ & _ & _ & Hword & _ & Hsign).
    long_jump. wps_bind. iPoseProof (read_min_magnitude _ _ _ _ _ _ Hsign Hword Hsv Hxv) as "#Htest".
    iApply ("Htest" with "[$Hs $Hx]"). iIntros (v Hv) "[Hs Hx]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iPoseProof (long_last_stack _ _ _ _ _ Hl Hsv Hxv with "[$Ha $Hi $Hp $Hv $Hs $Hx]") as "Hstack".
    have Hresult := large_signed_word _ _ Hs Hlarge. destruct (is_signed_min s x).
    - rewrite Hresult. by iApply (wps_return_min with "Hstack Hexit").
    - long_jump. long_jump. by iApply (long_overflow _ _ _ _ Hresult with "Hstack Hexit").
  Qed.

  Lemma wps_long_finish env frame sv xv s x Φ :
    long_frame_layout frame -> val_to_Z sv i32 = Some s -> val_to_Z xv u64 = Some x ->
    nonzero_sign s ->
    long_last frame sv xv -∗ long_exit env frame (x * s) Φ -∗
    WPs Goto "#6" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    iIntros (Hl Hsv Hxv Hs) "(Ha & Hi & Hp & Hv & Hs & Hx) Hexit".
    pose proof Hl as (_ & _ & _ & Hword & _).
    long_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hword Hxv with "Hx"). iIntros "Hx". wp_bind.
    iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext.
    iApply (wp_int_le _ _ _ x (max_int i64)); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some. destruct (decide (x <= max_int i64)) as [Hlim|Hlim].
    - rewrite (bool_decide_true _ Hlim).
      by iApply (wps_small_long _ _ _ _ _ _ _ Hl Hsv Hxv Hs Hlim with "[$Ha $Hi $Hp $Hv $Hs $Hx] Hexit").
    - rewrite (bool_decide_false _ Hlim).
      by iApply (wps_large_long _ _ _ _ _ _ _ Hl Hsv Hxv Hs Hlim with "[$Ha $Hi $Hp $Hv $Hs $Hx] Hexit").
  Qed.
End Finish.
