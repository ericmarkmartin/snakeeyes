From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import TruthOps Payload LongWord GCMalloc
  ListAppendCode ListCells ListGrowth.

Local Open Scope Z_scope.

Definition skip_growth (a b c get : loc) :=
  (((use{IntOp i64} (Val b)) -{IntOp i64, IntOp i64} (size_call_expr get a))
      >{IntOp i64, IntOp i64, i32}
    (UnOp (CastOp $ IntOp i64) (IntOp u64)
      ((use{IntOp u64} (Val c)) -{IntOp u64, IntOp u64}
        (UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} (Val b))))))%E.

Definition growth_limit (c : loc) :=
  ((UnOp (CastOp $ IntOp size_t) (IntOp u64) (use{IntOp u64} (Val c)))
    ≤{IntOp size_t, IntOp size_t, i32}
    ((UnOp (CastOp $ IntOp size_t) (IntOp u64)
      (UnOp (CastOp $ IntOp u64) (IntOp i64) (i2v 9223372036854775807 i64)))
      /{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Definition growth_bytes (c : loc) :=
  (UnOp (CastOp $ IntOp u64) (IntOp size_t)
    ((UnOp (CastOp $ IntOp size_t) (IntOp u64) (use{IntOp u64} (Val c)))
      ×{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Section GrowthChecks.
  Context `{!refinedcG Σ}.

  (* A one-element insertion is always smaller than the extra space
     reserved by the growth rule, so the "do not overallocate" branch
     cannot be taken on this path. *)
  Lemma wp_skip_growth a b c get p n v u (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) ->
    has_layout_loc c (it_layout u64) -> val_to_Z v i64 = Some (n+1) ->
    val_to_Z u u64 = Some (grown_slots (n+1)) -> 0 < n+1 ≤ max_int i64 ->
    fntbl_entry get impl_Py_SIZE -∗ a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗
    list_size_cell p n -∗
    (a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗ list_size_cell p n -∗ Φ (i2v 0 i32)) -∗
    WP skip_growth a b c get {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hc Hv Hu Hx) "#Hget Ha Hb Hc Hn HΦ".
    destruct (growth_range _ Hx) as (Hx' & _ & _ & _ & _ & Hextra).
    iPoseProof (read_list_size _ p n with "Hget") as "#Hread".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hread") as "#Hcall".
    rewrite /skip_growth. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply ("Hcall" with "[$Ha $Hn]"). iIntros (m Hm) "[Ha Hn]".
    iApply (wp_int_arithop _ _ _ _ (n+1) n (n+1-n)); [done|done|done| |].
    { replace (n+1-n) with 1 by lia. done. }
    iIntros (delta Hd). iNext.
    iApply wp_right_operand. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_integer_cast _ _ _ _ _ Hv Hx'). iIntros (v' Hv').
    set extra := grown_slots (n+1) - (n+1).
    iApply (wp_int_arithop _ _ _ _ (grown_slots (n+1)) (n+1) extra); [done|done|done| |].
    { change (3 ≤ extra ≤ 2^63-1) in Hextra. change (0 ≤ extra ≤ 2^64-1). lia. }
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ extra); [by eapply val_to_of_Z| |].
    { change (3 ≤ extra ≤ 2^63-1) in Hextra. change (-2^63 ≤ extra ≤ 2^63-1). lia. }
    iIntros (s Hs). iApply (wp_int_gt _ _ _ (n+1-n) extra); [by eapply val_to_of_Z|done|].
    iNext. rewrite bool_decide_false; last lia. by iApply ("HΦ" with "Ha Hb Hc Hn").
  Qed.

  Lemma wp_growth_limit c u m (Φ : val -> iProp Σ) :
    has_layout_loc c (it_layout u64) -> val_to_Z u u64 = Some m ->
    c ↦ u -∗ (c ↦ u -∗ Φ (i2v (bool_to_Z (bool_decide (fits_slots m))) i32)) -∗
    WP growth_limit c {{ Φ }}.
  Proof.
    iIntros (Hc Hu) "Hc HΦ". rewrite /growth_limit.
    iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply (wp_integer_cast _ _ m); [done|exact (val_to_Z_in_range _ _ _ Hu)|].
    iIntros (v Hv). iApply wp_right_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (max_int i64) size_t) (max_int i64)); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (max_int i64) 8 (max_int i64 / 8)); [done|done|done|done|].
    iIntros (limit Hl). iNext.
    iApply (wp_int_le _ _ _ m (max_int i64 / 8)); [done|by eapply val_to_of_Z|].
    iNext. by iApply ("HΦ" with "Hc").
  Qed.

  Lemma wp_growth_bytes c u m (Φ : val -> iProp Σ) :
    has_layout_loc c (it_layout u64) -> val_to_Z u u64 = Some m -> m * 8 ∈ u64 ->
    c ↦ u -∗ (∀ v, ⌜val_to_Z v u64 = Some (m * 8)%Z⌝ -∗ c ↦ u -∗ Φ v) -∗
    WP growth_bytes c {{ Φ }}.
  Proof.
    iIntros (Hc Hu Hm) "Hc HΦ". rewrite /growth_bytes.
    iApply wp_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply (wp_integer_cast _ _ m); [done|exact (val_to_Z_in_range _ _ _ Hu)|].
    iIntros (v Hv). iApply (wp_int_arithop _ _ _ _ m 8 (m * 8)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ (m * 8)); [by eapply val_to_of_Z|done|].
    iIntros (w Hw). by iApply ("HΦ" with "[] Hc").
  Qed.
End GrowthChecks.
