From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ListCells ListSliceCode ListSliceFrame ListSliceBody.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition reduced_length e f l :=
  (size_call_expr (sl_size e) (sf_self f) +{IntOp i64, IntOp i64}
    use{IntOp i64} (Val (sv_delta l)))%E.

Section Delta.
  Context `{!refinedcG Σ}.

  Lemma wp_slice_difference a b v u x y z (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout i64) -> has_layout_loc b (it_layout i64) ->
    val_to_Z v i64 = Some x -> val_to_Z u i64 = Some y -> x - y = z -> z ∈ i64 ->
    a ↦ v -∗ b ↦ u -∗ (∀ r, ⌜val_to_Z r i64 = Some z⌝ -∗ a ↦ v -∗ b ↦ u -∗ Φ r) -∗
    WP ((use{IntOp i64} (Val a)) -{IntOp i64, IntOp i64} (use{IntOp i64} (Val b)))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hv Hu <- Hz) "Ha Hb Hnext". iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hb"). iIntros "Hb".
    iApply (wp_int_arithop _ _ _ _ x y (x-y)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] Ha Hb"). by iPureIntro; eapply val_to_of_Z.
  Qed.

  Lemma read_reduced_length e f l p n :
    slice_layout f -> 0 < n -> fntbl_entry (sl_size e) impl_Py_SIZE -∗
    reads_size (sf_self f ↦ val_of_loc p ∗ list_size_cell p n ∗ number (sv_delta l) (-1))
      (reduced_length e f l) (n - 1).
  Proof.
    iIntros ([Ha _] Hpos) "#Hsize !>". iIntros (Φ) "(Ha & Hn & Hd) Hnext".
    iDestruct "Hd" as (dv [Hd Hdv]) "Hd".
    iPoseProof (read_list_size _ p n with "Hsize") as "#Hlen".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hlen") as "#Hcall".
    rewrite /reduced_length. iApply wp_left_operand.
    iApply ("Hcall" with "[$Ha $Hn]"). iIntros (nv Hnv) "[Ha Hn]".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hd Hdv with "Hd"). iIntros "Hd".
    iApply (wp_int_arithop _ _ _ _ n (-1) (n + -1)); [done|done|done| |].
    { have Hrange := val_to_Z_in_range _ _ _ Hnv.
      change (-2^63 ≤ n ≤ 2^63-1) in Hrange. change (-2^63 ≤ n + -1 ≤ 2^63-1). lia. }
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] [$Ha $Hn Hd]").
    - iPureIntro. replace (n - 1) with (n + -1) by lia. by eapply val_to_of_Z.
    - iExists dv. by iFrame.
  Qed.

  Lemma wps_delete_delta e f l p iv jv i n Φ :
    slice_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some (i+1) -> 0 < n ->
    fntbl_entry (sl_size e) impl_Py_SIZE -∗ list_size_cell p n -∗ slice_args_at f p iv jv -∗
    number (sv_count l) 0 -∗ sv_original l ↦|it_layout i64| -∗ sv_delta l ↦|it_layout i64| -∗
    (list_size_cell p n -∗ slice_args_at f p iv jv -∗ slice_counts l -∗
      WPs Goto (if decide (n = 1) then "#33" else "#4") {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#3" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros (Hlayout Hi Hj Hpos) "#Hsize Hn (Ha & Hb & Hc & Hd) Hcount Ho Hdelta Hnext".
    iPoseProof (read_reduced_length _ _ l p n Hlayout Hpos with "Hsize") as "#Hnew".
    destruct Hlayout as [Ha [Hb [Hc Hd]]].
    iDestruct "Hcount" as (zv [Hz Hzv]) "Hz".
    locked_jump. wps_bind.
    iApply (wp_slice_difference _ _ _ _ _ _ 1 _ Hc Hb Hj Hi ltac:(lia) ltac:(done)
      with "Hc Hb"). iIntros (ov Hov) "Hc Hb".
    iApply (wps_store _ _ _ (IntOp i64) with "Ho"); first exact (val_to_Z_length _ _ _ Hov).
    iIntros (Ho) "Ho". wps_bind.
    iApply (wp_slice_difference _ _ _ _ _ _ (-1) _ Hz Ho Hzv Hov eq_refl ltac:(done)
      with "Hz Ho"). iIntros (dv Hdv) "Hz Ho".
    iApply (wps_store _ _ _ (IntOp i64) with "Hdelta"); first exact (val_to_Z_length _ _ _ Hdv).
    iIntros (Hdelta) "Hdelta". wps_bind. iApply wp_left_operand.
    iApply ("Hnew" with "[$Ha $Hn Hdelta]"); first by iExists dv; iFrame.
    iIntros (r Hr) "(Ha & Hn & Hdelta)". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ (n-1) 0); [done|done|]. iNext.
    iSpecialize ("Hnext" with "Hn [$Ha $Hb $Hc $Hd] [Hz Ho Hdelta]").
    { iFrame "Hdelta". iSplitL "Hz"; [iExists zv|iExists ov]; by iFrame. }
    destruct (decide (n = 1)).
    - rewrite bool_decide_true; last lia. by iApply (wps_if _ _ _ _ _ _ _ 1).
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by locked_jump.
  Qed.
End Delta.
