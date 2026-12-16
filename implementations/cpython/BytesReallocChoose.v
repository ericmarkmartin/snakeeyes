From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Payload SequenceCheck
  CountWord Increment TupleUnique BytesReallocFrame BytesReallocGuard.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_choose old n :=
  if bool_decide (old = 0) then "#23"
  else if bool_decide (n = 0) then "#21" else "#22".

Definition br_positive refs := if bool_decide (refs ≠ 1) then "#14" else "#20".

Section Choose.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_br_is_zero a i join yes no Q Φ :
    integer_field a i64 i -∗
    (integer_field a i64 i -∗ WPs (if bool_decide (i = 0) then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: BinOp (EqOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val a))
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32)) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros "Ha Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ _ 0 _ Hv); first done. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (i = 0)); by iApply ("Hnext" with "Ha").
  Qed.

  (* Neither empty shortcut reads the reference count. *)
  Lemma wps_br_choose e s pv n p old Φ :
    br_saved s pv n p old -∗
    (br_saved s pv n p old -∗ WPs Goto (br_choose old n) {{ br_blocks e s, br_post s Φ }}) -∗
    WPs Goto "#26" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "([Ha Hb] & Hv & Ho & Ht) Hnext". rewrite /br_choose.
    br_jump. br_jump. iApply (wps_br_is_zero with "Ho"). iIntros "Ho".
    destruct (bool_decide (old = 0)).
    - by iApply ("Hnext" with "[$Ha $Hb $Hv $Ho $Ht]").
    - br_jump. br_jump. iApply (wps_br_is_zero with "Hb"). iIntros "Hb".
      destruct (bool_decide (n = 0)); by iApply ("Hnext" with "[$Ha $Hb $Hv $Ho $Ht]").
  Qed.

  Lemma wps_br_count e s pv n p old refs Φ :
    fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    br_saved s pv n p old -∗ low_count p refs -∗ upper_half p -∗
    (br_saved s pv n p old -∗ low_count p refs -∗ upper_half p -∗
      WPs Goto (br_positive refs) {{ br_blocks e s, br_post s Φ }}) -∗
    WPs Goto "#22" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "#Hcount (Hab & [%Hv Hv] & Ho & Ht) Hlo Hhi Hnext".
    iPoseProof (read_Py_REFCNT _ p refs with "Hcount") as "#Hread".
    iPoseProof (read_size_call _ _ _ _ _ Hv with "Hread") as "#Hcall".
    br_jump. br_jump. wps_bind. iApply wp_left_operand.
    iApply ("Hcall" with "[$Hv $Hlo $Hhi]"). iIntros (v Hr) "(Hv & Hlo & Hhi)".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_ne _ _ _ _ 1 _ Hr); first done. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    rewrite /br_positive. destruct (bool_decide (refs ≠ 1));
      by iApply ("Hnext" with "[$Hab $Hv $Ho $Ht] Hlo Hhi").
  Qed.
End Choose.
