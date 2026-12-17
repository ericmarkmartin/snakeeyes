From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell TruthOps UCS4Widen
  Payload UnicodeJoinProbe UnicodeRegisters UnicodeTailFrame UnicodeTailRead.

Local Open Scope Z_scope.

Definition ut_scale (left right : expr) :=
  (left ×{IntOp i64, IntOp i64} (UnOp (CastOp (IntOp i64)) (IntOp i32) right))%E.
Definition ut_width e f := unicode_kind_expr (ut_kind e) (ut_sub f).
Definition ut_displacement e f := ut_scale (ut_at (ut_pos f)) (ut_width e f).
Definition ut_position e f :=
  ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val (ut_ldata f))))
    at_offset{it_layout u8, PtrOp, IntOp i64} (ut_displacement e f))%E.
Definition ut_amount e f :=
  UnOp (CastOp (IntOp u64)) (IntOp i64)
    (ut_scale (size_call_expr (ut_length e) (ut_sub f)) (ut_width e f)).

Section Scale.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Lemma ut_kind_field e f q width P :
    uj_value P (call_ptr (ut_kind e) q) i32 width -∗
    uj_value (pointer_word (ut_sub f) q ∗ P) (ut_width e f) i32 width.
  Proof.
    iIntros "#Hkind !>" (Φ) "[Hq HP] Hnext". rewrite /ut_width /unicode_kind_expr.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hq"). iIntros "Hq". iApply ("Hkind" with "HP").
    iIntros (v Hv) "HP". by iApply ("Hnext" with "[] [$Hq $HP]").
  Qed.

  (* Both signed products re-read the needle's storage width. The
     size expression also re-reads the needle's length. *)
  Lemma ut_product left right R n width :
    width*n ∈ i64 -> reads_size R left n -∗ uj_value R right i32 width -∗
    reads_size R (ut_scale left right) (width*n).
  Proof.
    iIntros (Hfit). iIntros "#Hn #Hwidth !>" (Φ) "HR Hnext". rewrite /ut_scale.
    iApply wp_left_operand. iApply ("Hn" with "HR"). iIntros (v Hv) "HR".
    iApply wp_right_operand. iApply wp_operand. iApply ("Hwidth" with "HR").
    iIntros (w Hw) "HR". iApply (wp_integer_cast _ _ _ _ _ Hw).
    { have Hbound := val_to_Z_in_range _ _ _ Hw. change (-2^31 ≤ width ≤ 2^31-1) in Hbound.
      change (-2^63 ≤ width ≤ 2^63-1). lia. }
    iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ n width (width*n)); [done|done|by rewrite Z.mul_comm|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] HR"). by rewrite (val_to_of_Z _ _ _ _ Hr).
  Qed.

  Lemma ut_count_bytes e f q n width P :
    width*n ∈ i64 -> width*n ∈ u64 ->
    reads_size P (call_ptr (ut_length e) q) n -∗ uj_value P (call_ptr (ut_kind e) q) i32 width -∗
    uj_value (pointer_word (ut_sub f) q ∗ P) (ut_amount e f) u64 (width*n).
  Proof.
    iIntros (Hfit Hu). iIntros "#Hlen #Hkind !>" (Φ) "HR Hnext".
    iPoseProof (read_uj_value _ _ (ut_sub f) with "Hlen") as "#Hcount".
    iPoseProof (ut_kind_field e f with "Hkind") as "#Hwidth".
    iApply wp_operand. iApply (ut_product _ _ _ _ _ Hfit with "Hcount Hwidth HR").
    iIntros (v Hv) "HR". iApply (wp_integer_cast _ _ _ _ _ Hv Hu).
    iIntros (w Hw). by iApply ("Hnext" with "[] HR").
  Qed.

  Lemma ut_data_position e f q d off width P :
    width*off ∈ i64 -> loc_in_bounds (d +ₗ (width*off)%Z) 0 -∗
    uj_value P (call_ptr (ut_kind e) q) i32 width -∗
    reads_ptr (pointer_word (ut_ldata f) d ∗ integer_field (ut_pos f) i64 off ∗
      pointer_word (ut_sub f) q ∗ P) (ut_position e f) (d +ₗ (width*off)%Z).
  Proof.
    iIntros (Hfit). iIntros "#Hb #Hkind !>" (Φ) "[Hd HR] Hnext".
    iPoseProof (ut_kind_field e f with "Hkind") as "#Hwidth".
    rewrite /ut_position. iApply wp_left_operand.
    iApply (ut_product _ _ _ _ _ Hfit with "[] [] HR").
    { iIntros "!>" (Ψ) "[Ho Hrest] Hcont".
      iApply (wp_read_integer with "Ho"). iIntros (u Hu) "Ho".
      by iApply ("Hcont" with "[] [$Ho $Hrest]"). }
    { iApply (uj_access with "[] Hwidth"). iIntros "!> [Ho Hrest]".
      iFrame "Hrest". iIntros "Hrest". by iFrame. }
    iIntros (v Hv) "HR". iApply wp_right_operand.
    iApply (read_cast with "[] Hd"); first iApply read_cursor. iIntros "Hd".
    iApply (wp_ptr_offset _ _ d _ _ (width*off)); [apply val_to_of_loc|done| |].
    { by rewrite offset_loc_sz1. }
    iNext. rewrite offset_loc_sz1; last done. by iApply ("Hnext" with "[$Hd $HR]").
  Qed.
End Scale.
