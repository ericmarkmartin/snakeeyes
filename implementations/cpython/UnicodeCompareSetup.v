From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell NamedLocals UCS4Input
  UCS4Widen UnicodeUnit UnicodeComparePlan UnicodeCompareFrame UnicodeCompareLabels
  UnicodeCompareBlocks UnicodeCompareInit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Setup.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition uo_empty t :=
    (uo_p1 t ↦|void*| ∗ uo_p2 t ↦|void*| ∗ uo_end t ↦|void*| ∗
     uo_c1 t ↦|it_layout u32| ∗ uo_c2 t ↦|it_layout u32|)%I.

  Definition uo_words t x y :=
    (integer_field (uo_c1 t) u32 x ∗ integer_field (uo_c2 t) u32 y)%I.

  Definition uo_cursors t d r z :=
    (pointer_word (uo_p1 t) d ∗ pointer_word (uo_p2 t) r ∗ pointer_word (uo_end t) z)%I.

  Definition uo_ready t d r z :=
    (uo_cursors t d r z ∗ uo_c1 t ↦|it_layout u32| ∗ uo_c2 t ↦|it_layout u32|)%I.

  Lemma uo_bank f k : uo_free f (UOLoop k) ⊣⊢ uo_empty (uo_regs f k).
  Proof.
    rewrite /uo_free /named_cells /uo_case_slots !big_sepL_cons big_sepL_nil right_id. done.
  Qed.

  Lemma uo_reset t d r z : uo_ready t d r z -∗ uo_empty t.
  Proof.
    iIntros "((Hd & Hr & Hz) & Hx & Hy)".
    iDestruct (forget_word with "Hd") as "Hd". iDestruct (forget_word with "Hr") as "Hr".
    iDestruct (forget_word with "Hz") as "Hz". by iFrame.
  Qed.

  Lemma wps_uo_copy_cursor a b d next Q Φ :
    pointer_word a d -∗ b ↦|void*| -∗
    (pointer_word a d -∗ pointer_word b d -∗ WPs next {{ Q, Φ }}) -∗
    WPs (Val b <-{PtrOp} uo_cast a; next) {{ Q, Φ }}.
  Proof.
    iIntros "Ha Hb Hnext". wps_bind. iApply (read_cast with "[] Ha"); first iApply read_cursor.
    iIntros "Ha". iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". by iApply ("Hnext" with "Ha [$Hb]").
  Qed.

  Lemma wps_uo_setup f t d r width len first Q Φ :
    loc_in_bounds (source_at d width len) 0 -∗ uo_spans f d r (Z.of_nat len) -∗ uo_empty t -∗
    (uo_spans f d r (Z.of_nat len) -∗ uo_ready t d r (source_at d width len) -∗
      WPs Goto first {{ Q, Φ }}) -∗
    WPs uo_setup f t width first {{ Q, Φ }}.
  Proof.
    iIntros "#Hb (Hd & Hr & Hlen) (Hx & Hy & Hz & Hu & Hv) Hnext".
    rewrite /uo_setup.
    iApply (wps_uo_copy_cursor with "Hd Hx"). iIntros "Hd Hx".
    iApply (wps_uo_copy_cursor with "Hr Hy"). iIntros "Hr Hy".
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hlen"). iIntros (v Hv) "Hlen".
    iApply wp_right_operand. iApply (read_cursor with "Hx"). iIntros "Hx".
    iApply (wp_ptr_offset _ _ d _ _ (Z.of_nat len) with "Hb"); [apply val_to_of_loc|done|].
    iNext. iApply (wps_store _ _ _ PtrOp with "Hz"); first apply val_of_loc_n_length.
    iIntros (Hz) "Hz". iApply ("Hnext" with "[$Hd $Hr $Hlen]").
    iFrame "Hu Hv". by iFrame.
  Qed.
End Setup.
