From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen
  ReferenceTemps ReferenceWrappers Thread BytesReallocFrame BytesReallocGuard BytesRealloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_return (a : loc) :=
  IfE (IntOp i32)
    (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (!{PtrOp} (Val a)))%E (Val NULL_loc))
    (UnOp NegOp (IntOp i32) (i2v 1 i32)) (i2v 0 i32).
Definition br_drop e s :=
  (expr: release_local (br_dec e) (br_v s); Return (br_return (br_pv s)))%E.

Section Drop.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The old destructor may replace the caller's slot again. CPython
     tests the value found there after the callback, so the returned
     status need not describe the allocation performed before it. *)
  Definition br_test pv Φ :=
    ((∃ canonical, br_null canonical pv ∗ (br_null canonical pv -∗ Φ (i2v (-1) i32))) ∨
      ∃ q, loc_in_bounds q 0 ∗ pointer_word pv q ∗ (pointer_word pv q -∗ Φ (i2v 0 i32)))%I.

  Lemma wp_br_return a pv Φ :
    pointer_word a pv -∗ br_test pv Φ -∗
    WP br_return a {{ r, pointer_word a pv ∗ Φ r }}.
  Proof.
    iIntros "Ha Htest". rewrite /br_return.
    set test := BinOp _ _ _ _ _. wp_bind. subst test. iApply wp_left_operand. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iDestruct "Htest" as "[(%canonical & (%v & %Hv & %Hp & Hp) & Hnext)|(%q & #Hb & Hp & Hnext)]".
    - iApply (wp_reference_load _ _ _ _ Hp (proj1 Hv) with "Hp"). iIntros "Hp".
      iApply (wp_is_null _ _ (proj1 Hv)). iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iFrame "Ha". iApply "Hnext". iExists v. by iFrame.
    - iApply (read_cursor with "Hp"). iIntros "Hp".
      iApply (wp_test_nonnull with "Hb"). iApply (wp_if_int _ _ _ _ _ 0); first done.
      iApply @wp_value. iFrame "Ha". by iApply "Hnext".
  Qed.

  Lemma wps_br_drop e s pv n p old Φ :
    br_saved s pv n p old -∗ WP call_ptr (br_dec e) p {{ _, br_test pv Φ }} -∗
    WPs br_drop e s {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "([Ha Hb] & [%Hv Hv] & Ho & Ht) Hdrop".
    rewrite /br_drop. iApply (wps_release_local _ _ _ _ _ _ _ Hv with "Hv Hdrop").
    iIntros "Hv Htest". wps_bind.
    iPoseProof (wp_br_return with "Ha Htest") as "Hreturn".
    iApply (wp_wand with "Hreturn"). iIntros (r) "[Ha Hr]". iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_integer with "Hb") as "Hb".
    iPoseProof (forget_integer with "Ho") as "Ho". rewrite /br_post. by iFrame.
  Qed.
End Drop.
