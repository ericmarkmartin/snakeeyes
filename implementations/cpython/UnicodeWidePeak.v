From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UnicodeUnit
  UCS4Input UCS4Span UCS4Mask UCS4Start UCS4Widen UnicodeCopyLoops UnicodeCopyStart
  UnicodeClass UnicodeMaximum UnicodeUnitPeak UnicodeUnitCopy UnicodeScanClass
  UnicodeScanFrame UnicodeScanSave UnicodeScanLoops.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition us_init w f :=
  let width := us_width w in
  (Val (sf_last f) <-{IntOp u32} i2v (us_last_mask w) u32;
   Val (sf_limit f) <-{IntOp u32} UnOp (CastOp (IntOp u32)) (IntOp i32)
      (i2v (class_limit (us_ceiling w)) i32);
   Val (sf_n f) <-{IntOp i64} unit_distance (sf_begin f) (sf_end f) width;
   Val (sf_p f) <-{PtrOp} use{PtrOp} (Val (sf_begin f));
   Val (sf_until f) <-{PtrOp} ((use{PtrOp} (Val (sf_begin f)))
     at_offset{it_layout (unit_type width), PtrOp, IntOp u64} (unroll_expr (sf_n f)));
   us_save f CompactASCII (Goto "#1"))%E.

Lemma us_init_lookup w f : us_blocks w f !! "#0" = Some (us_init w f).
Proof. by destruct w. Qed.

Section Scan.
  Context `{!refinedcG Σ}.
  Variable w : us_format.
  Local Notation width := (us_width w).

  (* Every unit consumes at least two bytes. The represented source
     already ensures that the pointer difference fits Py_ssize_t. *)
  Lemma us_signed_count d q s :
    d ↦{q} native_units width s -∗ ⌜character_count s ∈ i64⌝.
  Proof.
    iIntros "Hraw". iDestruct (uu_size_fits with "Hraw") as %Hfit. iPureIntro.
    change (0 ≤ unit_kind width * character_count s ≤ 2^64-1) in Hfit.
    change (-2^63 ≤ character_count s ≤ 2^63-1).
    destruct w; cbn [unit_kind us_width] in Hfit; lia.
  Qed.

  Theorem wp_us_scan api d q s :
    0 < character_count s -> uu_native width s ->
    has_layout_loc d (it_layout (unit_type width)) ->
    fntbl_entry api (us_body w) -∗ d ↦{q} native_units width s -∗ uu_scan api d q width s.
  Proof.
    iIntros (Hn Hvalid Hd) "Hfn Hraw". iApply (wp_us_frame with "Hfn").
    iIntros (f) "Ha He (Hl & Hch & Hm & Hb & Hu) Hp Hz Hn".
    iDestruct (us_signed_count with "Hraw") as %Hfit.
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hraw") as "#Hstart".
    iDestruct (source_end_bounds with "Hraw") as "#Hend".
    iDestruct (cw_rounded_bound with "Hraw") as "#Huntil".
    iApply (wps_goto _ _ _ _ (us_init_lookup w f)). iNext. rewrite /us_init.
    iApply (wps_set_integer _ _ _ (us_last_mask w) with "Hu"); first by destruct w.
    iIntros "Hu". iApply (wps_set_cast _ _ _ (class_limit (us_ceiling w)) with "Hl");
      [by destruct w|by destruct w|]. iIntros "Hl".
    wps_bind. iApply (wp_unit_distance_at _ _ width d (length s) _ _
      Hfit (cw_live _ _ _ _ _ Hn) with "Hstart Hend Ha He Hraw").
    iIntros (x Hx) "Ha He Hraw". iApply (wps_set_integer _ _ _ _ _ _ _ Hx with "Hn").
    iIntros "Hn". wps_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wps_set_word with "Hp"). iIntros "Hp". wps_bind. iApply wp_left_operand.
    iApply (wp_unroll_expr _ (length s) with "Hn"). iIntros (u Hu) "Hn".
    iApply wp_right_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ d _ _ (Z.of_nat (unrolled (length s))) with "Huntil");
      [apply val_to_of_loc|done|]. iNext.
    iApply (wps_set_word with "Hz"). iIntros "Hz".
    iDestruct (forget_integer with "Hn") as "Hn". iDestruct (forget_word with "Ha") as "Ha".
    iApply (wps_us_save with "Hch Hm"). iIntros "Hch Hm".
    iApply (wps_us_loops w f _ _ _ _ Hn Hvalid Hd with "Hp He Hz [$Hl $Hch $Hm $Hb $Hu] Hraw").
    iIntros (v Hv) "Hp He Hz Hfree Hraw". rewrite /us_post. by iFrame.
  Qed.
End Scan.
