From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UnicodeUnit
  UCS4Input UCS4Widen UnicodeUnitFrame.

Local Open Scope Z_scope.

Definition uu_end width f :=
  ((use{PtrOp} (Val (uf_units f))) at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
    (use{IntOp i64} (Val (uf_count f))))%E.

Section Limit.
  Context `{!refinedcG Σ}.

  (* The same exclusive upper bound is formed for scanning and
     again if a narrower representation was selected. *)
  Lemma read_uu_end width f d n :
    loc_in_bounds (source_at d width n) 0 -∗
    reads_ptr (pointer_word (uf_units f) d ∗ integer_field (uf_count f) i64 (Z.of_nat n))
      (uu_end width f) (source_at d width n).
  Proof.
    iIntros "#Hb !>" (Φ) "[Ha Hn] Hnext". rewrite /uu_end.
    iApply wp_left_operand. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ d _ _ (Z.of_nat n) with "Hb"); [apply val_to_of_loc|done|].
    iNext. by iApply ("Hnext" with "[$Ha $Hn]").
  Qed.
End Limit.
