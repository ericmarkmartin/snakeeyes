From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Fields UCS4Widen UnicodeCopyScale.

Local Open Scope Z_scope.

Definition ul_at_byte (a : loc) (off : expr) :=
  ((use{PtrOp} (Val a)) at_offset{it_layout u8, PtrOp, IntOp i64} off)%E.

Section Offsets.
  Context `{!refinedcG Σ}.

  Lemma read_ul_byte a low d i :
    loc_in_bounds (d +ₗ i) 0 -∗
    reads_ptr (pointer_word a d ∗ integer_field low i64 i)
      (ul_at_byte a (use{IntOp i64} (Val low))%E) (d +ₗ i).
  Proof.
    iIntros "#Hb !>" (Φ) "[Ha Hi] Hnext".
    iApply wp_left_operand. iApply (wp_read_integer with "Hi"). iIntros (v Hv) "Hi".
    iApply wp_right_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ d _ _ i); [apply val_to_of_loc|done| |].
    { by rewrite offset_loc_sz1. }
    iNext. rewrite offset_loc_sz1; last done. by iApply ("Hnext" with "[$Ha $Hi]").
  Qed.

  (* The non-ASCII path uses a signed multiplication before
     adding the byte offset, even when the selected span is empty. *)
  Lemma read_ul_scaled a k low d width i :
    width * i ∈ i64 -> loc_in_bounds (d +ₗ (width * i)%Z) 0 -∗
    reads_ptr (pointer_word a d ∗ integer_field k i32 width ∗ integer_field low i64 i)
      (ul_at_byte a (cc_scaled k low)) (d +ₗ (width * i)%Z).
  Proof.
    iIntros (Hfit). iIntros "#Hb !>" (Φ) "(Ha & Hk & Hi) Hnext".
    iApply wp_left_operand. iApply (wp_cc_scaled _ _ _ _ _ Hfit with "Hk Hi").
    iIntros (v Hv) "Hk Hi". iApply wp_right_operand.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ d _ _ (width * i)); [apply val_to_of_loc|done| |].
    { by rewrite offset_loc_sz1. }
    iNext. rewrite offset_loc_sz1; last done.
    by iApply ("Hnext" with "[$Ha $Hk $Hi]").
  Qed.
End Offsets.
