From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen SequenceCheck LongWord Probe
  UnicodeJoinFrame UnicodeJoinProbe UnicodeAppendChoice.

Local Open Scope Z_scope.

Section Widths.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (x y : bool).

  Lemma ua_local api a p P it z :
    uj_value P (call_ptr api p) it z -∗
    uj_value (pointer_word a p ∗ P) (ua_local_call api a) it z.
  Proof.
    iIntros "#Hread !>" (Φ) "[Ha HP] Hnext".
    rewrite /ua_local_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
    by iApply ("Hnext" with "[] [$Ha $HP]").
  Qed.

  Lemma ua_read_width e s p q P c d :
    uj_value P (call_ptr (ua_kind e) p) i32 c -∗
    uj_value P (call_ptr (ua_kind e) q) i32 d -∗
    reads_flag (uj_args s p q ∗ P) (ua_width e s) (bool_decide (d ≤ c)).
  Proof.
    iIntros "#Hl #Hr !>" (Φ) "[[Ha Hb] HP] Hnext".
    iPoseProof (ua_local _ (uj_right s) with "Hr") as "#Hright".
    iPoseProof (ua_local _ (uj_left s) with "Hl") as "#Hleft".
    rewrite /ua_width. iApply wp_left_operand.
    iApply ("Hright" with "[$Hb $HP]"). iIntros (v Hv) "[Hb HP]".
    iApply wp_right_operand. iApply ("Hleft" with "[$Ha $HP]"). iIntros (u Hu) "[Ha HP]".
    iApply (wp_int_le _ _ _ _ _ _ Hv Hu). iNext.
    iApply ("Hnext" with "[] [$Ha $Hb $HP]"). iPureIntro. apply i2v_bool_Some.
  Qed.

  (* The argument to ! is unsigned. RefinedC first compares it
     with an unsigned zero and casts the signed result to unsigned. *)
  Lemma ua_ascii_neg P e x :
    uj_value P e u32 (bool_to_Z x) -∗
    uj_value P (UnOp (CastOp (IntOp u32)) (IntOp i32)
      (BinOp (EqOp i32) (IntOp u32) (IntOp u32)
        (UnOp (CastOp (IntOp u32)) (IntOp i32) (Val (i2v 0 i32))) e)) u32 (bool_to_Z (negb x)).
  Proof.
    iIntros "#Hread !>" (Φ) "HP Hnext". iApply wp_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    iApply wp_right_operand. iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
    iApply (wp_int_eq (i2v 0 u32) _ u32 0 _ _ ltac:(done) Hv). iNext.
    destruct x.
    - iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
      by iApply ("Hnext" with "[] HP").
    - iApply (wp_cast_int _ _ (i2v 1 u32) 1); [done|done|]. iNext.
      by iApply ("Hnext" with "[] HP").
  Qed.

  Lemma ua_unsigned_branch P e x yes no (Φ : val -> iProp Σ) :
    uj_value P e u32 (bool_to_Z x) -∗ P -∗
    (P -∗ WP (if x then yes else no) {{ Φ }}) -∗ WP IfE (IntOp u32) e yes no {{ Φ }}.
  Proof.
    iIntros "#Hread HP Hnext". wp_bind.
    iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
    iApply (wp_if_int _ _ _ _ _ _ Hv). destruct x; by iApply "Hnext".
  Qed.

  Lemma ua_read_ascii e s p q P x y :
    uj_value P (call_ptr (ua_ascii e) p) u32 (bool_to_Z x) -∗
    (□ (⌜x = true⌝ -∗ uj_value P (call_ptr (ua_ascii e) q) u32 (bool_to_Z y))) -∗
    reads_flag (uj_args s p q ∗ P) (ua_ascii_change e s) (x && negb y).
  Proof.
    iIntros "#Hl #Hr !>" (Φ) "[[Ha Hb] HP] Hnext".
    iPoseProof (read_uj_value _ _ (uj_left s) with "Hl") as "#Hleft".
    rewrite /ua_ascii_change /LogicalAnd.
    iApply (ua_unsigned_branch with "Hleft [$Ha $HP]"). iIntros "[Ha HP]".
    destruct x; last first.
    { iApply @wp_value. by iApply ("Hnext" with "[] [$Ha $Hb $HP]"). }
    iPoseProof (read_uj_value _ _ (uj_right s) with "(Hr [])") as "#Hright"; first done.
    iPoseProof (ua_ascii_neg with "Hright") as "#Hneg".
    iApply (ua_unsigned_branch with "Hneg [$Hb $HP]"). iIntros "[Hb HP]".
    destruct y; iApply @wp_value; by iApply ("Hnext" with "[] [$Ha $Hb $HP]").
  Qed.
End Widths.
