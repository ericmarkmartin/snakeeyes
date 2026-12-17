From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell TruthOps UnicodeUnit
  UCS4Input UCS4Widen UCS4Span UnicodeJoinProbe UnicodeSpanCopy UnicodeUnitFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uu_scaled width (b : loc) :=
  (UnOp (CastOp (IntOp u64)) (IntOp size_t)
    ((i2v (it_layout (unit_type width)).(ly_size) size_t) ×{IntOp size_t, IntOp size_t}
      (UnOp (CastOp (IntOp size_t)) (IntOp i64) (use{IntOp i64} (Val b)))))%E.

Definition uu_extent width b :=
  match width with ByteWidth => uk_byte_count b | _ => uu_scaled width b end.

Definition uu_equal width :=
  match width with ByteWidth => "#3" | ShortWidth => "#5" | LongWidth => "#26" end.

Definition uu_return width f :=
  match width with ByteWidth => (Return (use{PtrOp} (Val (uf_res f))))%E | _ => Goto "#4" end.

Definition uu_copy_stmt e width f :=
  (expr: (uk_copy_expr (uu_copy e) (uu_data e) (uf_res f) (uf_units f)
    (uu_extent width (uf_count f))); uu_return width f)%E.

Lemma uu_copy_lookup e width f :
  uu_blocks e width f !! uu_equal width = Some (uu_copy_stmt e width f).
Proof. by destruct width. Qed.

Section Copy.
  Context `{!refinedcG Σ}.

  Lemma read_uu_scaled width b n :
    unit_kind width * n ∈ u64 ->
    ⊢ uj_value (integer_field b i64 n) (uu_scaled width b) u64 (unit_kind width * n).
  Proof.
    intros Hfit. iIntros "!>" (Φ) "Hb Hnext". rewrite /uu_scaled. iApply wp_operand.
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    have Hn : n ∈ size_t.
    { change (0 ≤ unit_kind width * n ≤ 2^64-1) in Hfit.
      change (0 ≤ n ≤ 2^64-1). have := unit_positive width. nia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hn). iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ (unit_kind width) n (unit_kind width * n));
      [by destruct width|done|done|done|].
    iIntros (r Hr). iNext.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr) Hfit). iIntros (z Hz).
    by iApply ("Hnext" with "[] Hb").
  Qed.

  Lemma read_uu_extent width b s :
    unit_kind width * character_count s ∈ u64 ->
    ⊢ uj_value (integer_field b i64 (character_count s)) (uu_extent width b)
      u64 (Z.of_nat (length (native_units width s))).
  Proof.
    intros Hfit. rewrite native_length. destruct width.
    - change (unit_kind ByteWidth) with 1. rewrite Z.mul_1_l.
      apply read_uk_byte_count. rewrite /character_count. lia.
    - by apply read_uu_scaled.
    - by apply read_uu_scaled.
  Qed.

  (* The source share itself certifies the byte extent passed to
     memcpy. Its type is unsigned, including the multiplication. *)
  Lemma uu_size_fits d q width s :
    d ↦{q} native_units width s -∗ ⌜(unit_kind width * character_count s)%Z ∈ u64⌝.
  Proof.
    iIntros "H". iDestruct (heap_mapsto_loc_in_bounds with "H") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo Hhi].
    iPureIntro. change (1 ≤ d.2) in Hlo.
    have Hmax : max_alloc_end = 18446744073709551614 by vm_compute. rewrite Hmax in Hhi.
    change (0 ≤ unit_kind width * character_count s ≤ 18446744073709551615).
    rewrite -native_length. lia.
  Qed.

  Lemma wps_uu_copy e width f p d q s R Φ :
    pointer_word (uf_res f) p -∗ pointer_word (uf_units f) d -∗
    integer_field (uf_count f) i64 (character_count s) -∗ d ↦{q} native_units width s -∗
    uk_copy (uu_copy e) (uu_data e) p (native_units width s) R -∗
    (pointer_word (uf_res f) p -∗ pointer_word (uf_units f) d -∗
      integer_field (uf_count f) i64 (character_count s) -∗ d ↦{q} native_units width s -∗
      R -∗ WPs uu_return width f {{ uu_blocks e width f, Φ }}) -∗
    WPs Goto (uu_equal width) {{ uu_blocks e width f, Φ }}.
  Proof.
    iIntros "Hr Hu Hn Hraw Hcopy Hnext". iDestruct (uu_size_fits with "Hraw") as %Hsize.
    iApply (wps_goto _ _ _ _ (uu_copy_lookup e width f)). iNext. rewrite /uu_copy_stmt.
    wps_bind. iApply (wp_uk_copy with "[] Hr Hu Hn Hraw Hcopy"); first by iApply read_uu_extent.
    iIntros (v) "Hr Hu Hn Hraw HR". iApply wps_exprs.
    iApply step_fupd_intro; first done. iNext. by iApply ("Hnext" with "Hr Hu Hn Hraw HR").
  Qed.
End Copy.
