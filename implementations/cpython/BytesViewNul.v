From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary StringBuffers.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen SequenceCheck Payload
  TruthOps BytePrefix CStringLength BytesViewCode BytesViewFrame BytesViewLength.

Local Open Scope Z_scope.

Definition bytes_compare e a (b : loc) :=
  BinOp (NeOp i32) (IntOp u64) (IntOp u64)
    (Call (Val (bv_strlen e)) [(use{PtrOp} (!{PtrOp} (Val b)))%E])
    (UnOp (CastOp (IntOp u64)) (IntOp i64) (size_call_expr (bv_length e) a)).

Section Compare.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  (* The source expression compares two calls. Caesium evaluates
     strlen first. Both services restore their separate inputs. *)
  Lemma wp_bytes_compare e a b p s q bs P Φ :
    (p +ₗ 32).2 ≠ 0 ->
    strlen_bytes (bv_strlen e) -∗
    fntbl_entry (bv_length e) (impl_PyBytes_GET_SIZE (bv_size e)) -∗
    reads_size P (call_ptr (bv_size e) p) (Z.of_nat (length bs)) -∗
    pointer_word a p -∗ pointer_word b s -∗ pointer_word s (p +ₗ 32) -∗
    (p +ₗ 32) ↦{q} terminated bs -∗ P -∗
    (pointer_word a p -∗ pointer_word b s -∗ pointer_word s (p +ₗ 32) -∗
      (p +ₗ 32) ↦{q} terminated bs -∗ P -∗ Φ (i2v (bool_to_Z (bytes_nul bs)) i32)) -∗
    WP bytes_compare e a b {{ Φ }}.
  Proof.
    iIntros (Hnz) "#Hstrlen Hcache Hsize Ha Hb Hs Hbytes HP Hnext".
    iPoseProof (read_bytes_length _ a with "Hcache Hsize") as "#Hget".
    rewrite /bytes_compare. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor b s) as "#Hslot". iPoseProof (read_word _ _ _ (p +ₗ 32)
      with "Hslot") as "#Hread".
    iApply ("Hread" with "[$Hb $Hs]"). iIntros "[Hb Hs]".
    iPoseProof (wp_strlen_bytes _ _ _ _ Hnz with "Hstrlen Hbytes") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hbytes]".
    iApply wp_right_operand. iApply wp_operand.
    iApply ("Hget" with "[$Ha $HP]"). iIntros (u Hu) "[Ha HP]".
    have Hb := val_to_Z_in_range _ _ _ Hu.
    have Hunsigned : Z.of_nat (length bs) ∈ u64.
    { change (-9223372036854775808 ≤ Z.of_nat (length bs) ≤ 9223372036854775807) in Hb.
      change (0 ≤ Z.of_nat (length bs) ≤ 18446744073709551615). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hu Hunsigned). iIntros (k Hk).
    iApply (wp_int_ne _ _ _ _ _ _ Hv Hk). iNext. rewrite bytes_nul_length.
    by iApply ("Hnext" with "Ha Hb Hs Hbytes HP").
  Qed.
End Compare.
