From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch TwoArgs.
From SnakeEyes.CPython Require Import TruthOps ASCIIMask ASCIIPrefix ASCIIMemory
  ASCIIOperands ASCIICursors UnicodeByteGuard UnicodeByteFrame UnicodeByteWords.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Scalar.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* The name scan_first denotes the original pointer in *p++.
     The existing slot is advanced before the saved byte is tested. *)
  Lemma wps_ub_scalar f q R p b tl :
    has_layout_loc (ub_cursor f) void* -> has_layout_loc (ub_end f) void* ->
    scan_view_at q R p [b] -∗ R -∗ ub_cursor f ↦ val_of_loc p -∗ ub_temps f -∗
    ub_end f ↦ val_of_loc (p +ₗ scan_size (b :: tl)) -∗
    (⌜byte_val b < 128⌝ -∗ R -∗ ub_cursor f ↦ val_of_loc (p +ₗ 1) -∗ ub_temps f -∗
      ub_end f ↦ val_of_loc (p +ₗ scan_size (b :: tl)) -∗
      WPs Goto "#1" {{ ub_blocks f, ub_post f R tl }}) -∗
    WPs Goto "#4" {{ ub_blocks f, ub_post f R (b :: tl) }}.
  Proof.
    iIntros (Hp Hz) "#Hview HR Hp (Hw & Hv & Hs) Hz Hnext".
    iDestruct (scan_end_bounds_at with "Hview HR") as "#Hb".
    indexed_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". iApply (wps_advance _ _ 1 _ _ _ Hp with "Hp Hb"); first done.
    iIntros "Hp". wps_bind. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_scan_octet_at _ _ _ _ _ _ Hs with "Hs Hview HR"). iIntros "Hs HR".
    iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
    iApply (wp_integer_cast _ _ (byte_val b)); first done.
    { have H := byte_in_range b. change (-2^31 ≤ byte_val b ≤ 2^31 - 1). lia. }
    iIntros (v Hval). iApply (wp_int_arithop _ _ _ _ (byte_val b) 128 (Z.land (byte_val b) 128));
      [done|done|done|done|].
    iIntros (z Hmask). iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hmask)).
    rewrite byte_mask. destruct (decide (byte_val b < 128)) as [Hlow|Hhigh].
    - have Hall : ub_ascii [b] by repeat constructor.
      rewrite (ub_post_skip _ _ [b] tl Hall). indexed_jump.
      by iApply ("Hnext" with "[] HR Hp [$Hw $Hv $Hs] Hz").
    - indexed_jump. iDestruct (forget_pointer _ _ Hp with "Hp") as "Hp".
      iDestruct (forget_pointer _ _ Hz with "Hz") as "Hz".
      iApply (wps_ub_limit with "Hp Hz [$Hw $Hv $Hs] HR").
      symmetry. apply ub_high. intros Hall. by inversion Hall.
  Qed.
End Scalar.
