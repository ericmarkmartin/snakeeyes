From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Unary.
From SnakeEyes.CPython Require Import ReserveCells Fields IntegerCell Payload PayloadCall
  UnicodeUnit UCS4Input.

Local Open Scope Z_scope.

Definition cw_pointer api (a k : loc) width :=
  ((UnOp (CastOp PtrOp) PtrOp (size_call_expr api a))
     at_offset{it_layout (unit_type width), PtrOp, IntOp i64} (use{IntOp i64} (Val k)))%E.

Definition cw_limit api a k (n : loc) width :=
  ((cw_pointer api a k width)
     at_offset{it_layout (unit_type width), PtrOp, IntOp i64} (use{IntOp i64} (Val n)))%E.

Section Pointers.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma read_cw_pointer api a k width obj p i P :
    reads_ptr P (call_ptr api obj) p -∗ loc_in_bounds (source_at p width i) 0 -∗
    reads_ptr (pointer_word a obj ∗ integer_field k i64 (Z.of_nat i) ∗ P)
      (cw_pointer api a k width) (source_at p width i).
  Proof.
    iIntros "#Hdata #Hb !>" (Φ) "(Ha & Hk & HP) Hnext".
    iPoseProof (read_payload_word a with "Hdata") as "#Hcall".
    iPoseProof (read_cast with "Hcall") as "#Hread".
    rewrite /cw_pointer. iApply wp_left_operand.
    iApply (wp_read_integer with "Hk"). iIntros (v Hv) "Hk".
    iApply wp_right_operand. iApply ("Hread" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply (wp_ptr_offset _ _ p _ _ (Z.of_nat i) with "Hb"); [apply val_to_of_loc|done|].
    iNext. by iApply ("Hnext" with "[$Ha $Hk $HP]").
  Qed.

  (* The source address expression occurs twice in each macro.
     Getting the end pointer reruns the getter before adding count. *)
  Lemma read_cw_limit api a k n width p i count P :
    reads_ptr P (cw_pointer api a k width) (source_at p width i) -∗
    loc_in_bounds (source_at (source_at p width i) width count) 0 -∗
    reads_ptr (P ∗ integer_field n i64 (Z.of_nat count))
      (cw_limit api a k n width) (source_at (source_at p width i) width count).
  Proof.
    iIntros "#Hread #Hb !>" (Φ) "[HP Hn] Hnext".
    rewrite /cw_limit. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_ptr_offset _ _ (source_at p width i) _ _ (Z.of_nat count) with "Hb");
      [apply val_to_of_loc|done|]. iNext. by iApply ("Hnext" with "[$HP $Hn]").
  Qed.
End Pointers.
