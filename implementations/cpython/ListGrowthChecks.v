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

  (* Py_ssize_t difference compared with the spare capacity. CPython
     computes the latter in size_t before casting the result back. *)
  Lemma wp_check_growth a b c get p n target v u (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) ->
    has_layout_loc c (it_layout u64) -> val_to_Z v i64 = Some target ->
    val_to_Z u u64 = Some (grown_slots target) -> 0 < target ≤ max_int i64 ->
    0 ≤ n ->
    fntbl_entry get impl_Py_SIZE -∗ a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗
    list_size_cell p n -∗
    (a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗ list_size_cell p n -∗ Φ (i2v (bool_to_Z
      (bool_decide (target - n > grown_slots target - target))) i32)) -∗
    WP skip_growth a b c get {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hc Hv Hu Hx Hn) "#Hget Ha Hb Hc Hn HΦ".
    destruct (growth_range _ Hx) as (Hx' & _ & _ & _ & _ & Hextra).
    iPoseProof (read_list_size _ p n with "Hget") as "#Hread".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hread") as "#Hcall".
    rewrite /skip_growth. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply ("Hcall" with "[$Ha $Hn]"). iIntros (m Hm) "[Ha Hn]".
    iApply (wp_int_arithop _ _ _ _ target n (target-n)); [done|done|done| |].
    { have Hrange := val_to_Z_in_range _ _ _ Hm.
      change (-2^63 ≤ n ≤ 2^63-1) in Hrange. change (0 < target ≤ 2^63-1) in Hx.
      change (-2^63 ≤ target-n ≤ 2^63-1). lia. }
    iIntros (delta Hd). iNext.
    iApply wp_right_operand. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hu with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_integer_cast _ _ _ _ _ Hv Hx'). iIntros (v' Hv').
    set extra := grown_slots target - target.
    iApply (wp_int_arithop _ _ _ _ (grown_slots target) target extra); [done|done|done| |].
    { change (3 ≤ extra ≤ 2^63-1) in Hextra. change (0 ≤ extra ≤ 2^64-1). lia. }
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ extra); [by eapply val_to_of_Z| |].
    { change (3 ≤ extra ≤ 2^63-1) in Hextra. change (-2^63 ≤ extra ≤ 2^63-1). lia. }
    iIntros (s Hs). iApply (wp_int_gt _ _ _ (target-n) extra); [by eapply val_to_of_Z|done|].
    iNext. by iApply ("HΦ" with "Ha Hb Hc Hn").
  Qed.

  (* Shrinking or growing by one item never triggers the branch that
     suppresses overallocation. Compute the signed size difference before
     comparing it with the unsigned extra space cast back to Py_ssize_t. *)
  Lemma wp_skip_growth_to a b c get p n target v u (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) ->
    has_layout_loc c (it_layout u64) -> val_to_Z v i64 = Some target ->
    val_to_Z u u64 = Some (grown_slots target) -> 0 < target ≤ max_int i64 ->
    0 ≤ n -> target - n ≤ 1 ->
    fntbl_entry get impl_Py_SIZE -∗ a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗
    list_size_cell p n -∗
    (a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗ list_size_cell p n -∗ Φ (i2v 0 i32)) -∗
    WP skip_growth a b c get {{ Φ }}.
  Proof.
    intros Ha Hb Hc Hv Hu Hx Hn Hchange.
    destruct (growth_range _ Hx) as (_ & _ & _ & _ & _ & Hextra).
    have Htest := wp_check_growth a b c get p n target v u Φ Ha Hb Hc Hv Hu Hx Hn.
    rewrite bool_decide_false in Htest; [done|lia].
  Qed.

  Lemma wp_skip_growth a b c get p n v u (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) ->
    has_layout_loc c (it_layout u64) -> val_to_Z v i64 = Some (n+1) ->
    val_to_Z u u64 = Some (grown_slots (n+1)) -> 0 < n+1 ≤ max_int i64 ->
    fntbl_entry get impl_Py_SIZE -∗ a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗
    list_size_cell p n -∗
    (a ↦ val_of_loc p -∗ b ↦ v -∗ c ↦ u -∗ list_size_cell p n -∗ Φ (i2v 0 i32)) -∗
    WP skip_growth a b c get {{ Φ }}.
  Proof.
    intros Ha Hb Hc Hv Hu Hx. by apply (wp_skip_growth_to _ _ _ _ _ n (n+1) _ _ _
      Ha Hb Hc Hv Hu Hx ltac:(lia) ltac:(lia)).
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
